"""Offline Continuon trial. Identities are simulated; one SQLite writer orders events."""
import json
import sqlite3
from contextlib import closing
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

POOLS = 'ABCD'
MENUS = {'left': ('AB',), 'right': ('CD',), 'root': ('AC', 'AD', 'BC', 'BD')}


class Denied(ValueError):
    """Rejected before commit."""


def positions(free, live, choice):
    for pool in choice:
        index = POOLS.index(pool)
        if pool in live and free[index]:
            reduced = list(free)
            reduced[index] -= 1
            yield pool, tuple(reduced)


def place(free, live, pending, held, moves, requests):
    """Serve a batch before another event. Return one winning allocation or None."""
    if not requests:
        return () if wins(free, live, pending, tuple(sorted(held)), moves) else None
    first, *tail = requests
    for pool, reduced in positions(free, live, first):
        rest = place(reduced, live, pending, held + ((first, pool),), moves, tail)
        if rest is not None:
            return (pool,) + rest
    return None


def repair(free, live, pending, held, moves, failed):
    survivors = tuple(pair for pair in held if pair[1] != failed)
    displaced = [choice for choice, pool in held if pool == failed]
    if len(displaced) > moves:
        return None
    return place(free, live.replace(failed, ''), pending, survivors, moves, displaced)


@lru_cache(maxsize=8192)
def wins(free, live, pending, held, moves):
    # Universal over next command and loss timing, existential over immediate routing.
    for owner in pending:
        rest = tuple(o for o in pending if o != owner)
        for choice in MENUS[owner]:
            if place(free, live, rest, held, moves, [choice]) is None:
                return False
    if live == POOLS:
        for failed in live:
            if repair(free, live, pending, held, moves, failed) is None:
                return False
    return True


def game(state):
    held = state['held']
    free = tuple(state['capacity'] - state['spent'][p]
                 - sum(pair[1] == p for pair in held.values()) for p in POOLS)
    pending = tuple(o for o in MENUS if o not in held)
    return free, state['live'], pending, tuple(map(tuple, held.values())), state['moves']


class Ledger:
    """Single trial per file. One two-step task per owner, no external effects."""

    def __init__(self, path):
        self.path = path

    def create(self, capacity=2, moves=2):
        if type(capacity) is not int or capacity < 1 or type(moves) is not int or moves < 0:
            raise Denied('invalid bounds')
        state = dict(capacity=capacity, moves=moves, live=POOLS, held={},
                     spent={p: 0 for p in POOLS},
                     tasks={o: dict(agent=o+'-old', epoch=0, step=0) for o in MENUS})
        if not wins(*game(state)):
            raise Denied('unfunded rights')
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute('BEGIN IMMEDIATE')
            db.execute('CREATE TABLE events (revision INTEGER PRIMARY KEY, event TEXT, state TEXT)')
            db.execute("INSERT INTO events VALUES (0, '[]', ?)", (json.dumps(state),))

    def read(self):
        with closing(sqlite3.connect(self.path)) as db:
            revision, data = db.execute(
                'SELECT revision,state FROM events ORDER BY revision DESC LIMIT 1').fetchone()
            return revision, json.loads(data)

    def submit(self, revision, actor, op, *args):
        with closing(sqlite3.connect(self.path)) as db, db:
            db.execute('BEGIN IMMEDIATE')
            current, data = db.execute(
                'SELECT revision,state FROM events ORDER BY revision DESC LIMIT 1').fetchone()
            if type(revision) is not int or revision != current:
                raise Denied('stale revision')
            state = json.loads(data)
            transition(state, actor, op, *args)
            params = game(state)
            if min(params[0]) < 0 or not wins(*params):
                raise Denied('reserved capacity')
            db.execute('INSERT INTO events VALUES (?,?,?)',
                       (revision+1, json.dumps([actor, op, *args]), json.dumps(state)))
            return state


def transition(state, actor, op, *args):
    tasks = state['tasks']
    free, live, pending, held, moves = game(state)
    match (op, *args):
        case ('replace', str(agent)) if actor in tasks and agent and agent not in (*tasks, 'trial'):
            task = tasks[actor]
            task.update(agent=agent, epoch=task['epoch']+1)
        case ('work', str(owner), epoch, step, str(pool)) if owner in tasks:
            task = tasks[owner]
            if actor != task['agent'] or type(epoch) is not int or epoch != task['epoch']:
                raise Denied('stale mandate')
            if type(step) is not int or step != task['step'] or step >= 2:
                raise Denied('task limit or duplicate')
            if pool not in state['spent'] or pool not in live:
                raise Denied('pool unavailable')
            state['spent'][pool] += 1
            task['step'] += 1
        case ('exercise', str(choice)) if actor in pending and choice in MENUS[actor]:
            rest = tuple(o for o in pending if o != actor)
            route = place(free, live, rest, held, moves, [choice])
            if route is None:
                raise RuntimeError('promised command cannot be routed')
            state['held'][actor] = [choice, route[0]]
        case ('loss', str(pool)) if actor == 'trial' and live == POOLS and pool in state['spent']:
            route = repair(free, live, pending, held, moves, pool)
            if route is None:
                raise RuntimeError('promised repair cannot be routed')
            state['live'] = live.replace(pool, '')
            displaced = [pair for pair in state['held'].values() if pair[1] == pool]
            for pair, destination in zip(displaced, route, strict=True):
                pair[1] = destination
        case _:
            raise Denied('unauthorized or invalid command')


def demo():
    with TemporaryDirectory() as directory:
        path = Path(directory) / 'trial.db'
        ledger = Ledger(path)
        ledger.create()
        ledger.submit(0, 'left-old', 'work', 'left', 0, 0, 'A')
        ledger.submit(1, 'left', 'replace', 'next')
        ledger = Ledger(path)
        rejected = []
        for actor, epoch, reason in [('left-old', 0, 'stale mandate'),
                                     ('next', 1, 'reserved capacity')]:
            try:
                ledger.submit(2, actor, 'work', 'left', epoch, 1, 'D')
            except Denied as e:
                if str(e) != reason:
                    raise
                rejected.append(reason)
            else:
                raise RuntimeError('accepted a forbidden step')
        ledger.submit(2, 'left', 'exercise', 'AB')
        ledger.submit(3, 'right', 'exercise', 'CD')
        ledger.submit(4, 'root', 'exercise', 'BC')
        before = ledger.submit(5, 'next', 'work', 'left', 1, 1, 'D')
        after = ledger.submit(6, 'trial', 'loss', 'B')
        if (before['held'] != {'left': ['AB','B'], 'right': ['CD','C'], 'root': ['BC','B']}
                or after['held'] != {'left': ['AB','A'], 'right': ['CD','C'], 'root': ['BC','C']}
                or Ledger(path).read() != (7, after)
                or after['tasks']['left'] != dict(agent='next', epoch=1, step=2)
                or after['spent'] != dict(A=1,B=0,C=0,D=1)):
            raise RuntimeError('unexpected trial outcome')
        return dict(rejected=rejected, before_loss=before['held'], after_loss=after['held'],
                    completed=after['tasks']['left'], spent=after['spent'], revision=7)


if __name__ == '__main__':
    print(json.dumps(demo(), indent=2))
