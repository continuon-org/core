import json
import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory

from delegation import Ledger, Denied, demo


class TestDelegation(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'state.db'
        self.db = Ledger(self.path)
        self.db.create()

    def reject(self, *args):
        old = self.db.read()
        with self.assertRaises(Denied):
            self.db.submit(*args)
        self.assertEqual(old, self.db.read())

    def test_demo(self):
        self.assertEqual(demo()['revision'], 7)

    def test_admission(self):
        for capacity, moves in [(1, 2), (10, 1), (2, -1), (1.5, 2)]:
            with self.assertRaises(Denied):
                Ledger(self.path.with_suffix('.other')).create(capacity, moves)

    def test_rotation_and_cap(self):
        self.reject(0, 'left-old', 'replace', 'friend')
        self.reject(0, 'left-old', 'exercise', 'AB')
        self.reject(0, 'left', 'exercise', 'CD')
        self.db.submit(0, 'left-old', 'work', 'left', 0, 0, 'A')
        self.db.submit(1, 'left', 'replace', 'friend')
        self.db.submit(2, 'left', 'replace', 'left-old')
        self.db = Ledger(self.path)
        self.reject(3, 'left-old', 'work', 'left', 0, 1, 'D')
        self.reject(3, 'left-old', 'work', 'left', 2, 0, 'D')
        self.reject(3, 'left-old', 'work', 'left', 2, 1, 'D')
        self.db.submit(3, 'left', 'exercise', 'AB')
        self.reject(4, 'left', 'exercise', 'AB')
        self.db.submit(4, 'right', 'exercise', 'CD')
        self.db.submit(5, 'root', 'exercise', 'BC')
        self.db.submit(6, 'left-old', 'work', 'left', 2, 1, 'D')
        self.db.submit(7, 'left', 'replace', 'friend')
        self.reject(8, 'friend', 'work', 'left', 3, 2, 'C')

    def test_loss_scope(self):
        self.reject(0, 'root', 'loss', 'A')
        self.db.submit(0, 'trial', 'loss', 'A')
        self.reject(1, 'trial', 'loss', 'B')
        self.reject(1, 'left-old', 'work', 'left', 0, 0, 'A')

    def test_cold_replacement_and_rehire(self):
        # No solver cache or Ledger object survives from one command to the next.
        program = """
import json, sys
from delegation import Ledger, Denied
db = Ledger(sys.argv[1])
try:
    db.submit(*json.loads(sys.argv[2]))
except Denied as exc:
    print(str(exc))
else:
    print("accepted")
"""
        def cold(*args, expect="accepted"):
            before = self.db.read()
            result = subprocess.check_output(
                [sys.executable, "-B", "-E", "-S", "-c", program,
                 str(self.path), json.dumps(args)],
                cwd=Path(__file__).resolve().parent, text=True, timeout=15)
            self.assertEqual(result.strip(), expect)
            if expect != "accepted":
                self.assertEqual(self.db.read(), before)
            else:
                self.assertEqual(self.db.read()[0], before[0]+1)

        cold(0, 'left-old', 'work', 'left', 0, 0, 'A')
        cold(1, 'left', 'replace', 'next')
        cold(2, 'next', 'work', 'left', 1, 1, 'D', expect='reserved capacity')
        cold(2, 'left', 'exercise', 'AB')
        cold(3, 'right', 'exercise', 'CD')
        cold(4, 'root', 'exercise', 'BC')
        cold(5, 'trial', 'loss', 'B')
        protected = {'left': ['AB', 'A'], 'right': ['CD', 'C'], 'root': ['BC', 'C']}
        self.assertEqual(self.db.read()[1]['held'], protected)
        cold(6, 'left', 'replace', 'left-old')
        cold(7, 'left-old', 'work', 'left', 0, 1, 'D', expect='stale mandate')
        cold(7, 'next', 'work', 'left', 1, 1, 'D', expect='stale mandate')
        cold(7, 'left-old', 'work', 'left', 2, 1, 'D')
        cold(8, 'left-old', 'work', 'left', 2, 1, 'D', expect='task limit or duplicate')
        revision, state = self.db.read()
        self.assertEqual(revision, 8)
        self.assertEqual(state['held'], protected)
        self.assertEqual(state['spent'], dict(A=1, B=0, C=0, D=1))
        self.assertEqual(state['tasks']['left'], dict(agent='left-old', epoch=2, step=2))

    def test_race(self):
        def work(pool):
            try:
                Ledger(self.path).submit(0, 'root-old', 'work', 'root', 0, 0, pool)
                return True
            except Denied as e:
                self.assertEqual(str(e), 'stale revision')
                return False
        with ThreadPoolExecutor(2) as workers:
            self.assertEqual(sum(workers.map(work, 'AB')), 1)
        self.assertEqual(sum(self.db.read()[1]['spent'].values()), 1)

    def test_all_traces_after_first_debit(self):
        # Reopen independent SQLite histories, check placements without calling solver.
        count = 0
        for root in ('AC', 'AD', 'BC', 'BD'):
            owners = {'left': 'AB', 'right': 'CD', 'root': root}
            for failed in ('A', 'B', 'C', 'D', None):
                events = list(owners) + (['trial'] if failed else [])
                for order in permutations(events):
                    db = Ledger(self.path.with_suffix('.'+str(count)))
                    db.create()
                    prior = db.submit(0, 'left-old', 'work', 'left', 0, 0, 'A')
                    seen = set()
                    for rev, actor in enumerate(order, 1):
                        if actor == 'trial':
                            state = db.submit(rev, actor, 'loss', failed)
                            self.assertNotIn(failed, state['live'])
                        else:
                            seen.add(actor)
                            state = db.submit(rev, actor, 'exercise', owners[actor])
                        self.assertEqual(set(state['held']), seen)
                        used = dict(A=1, B=0, C=0, D=0)
                        for key, (choice, dest) in state['held'].items():
                            self.assertEqual(choice, owners[key])
                            self.assertIn(dest, choice)
                            self.assertIn(dest, state['live'])
                            used[dest] += 1
                            if key in prior['held'] and prior['held'][key][1] in state['live']:
                                self.assertEqual(dest, prior['held'][key][1])
                        self.assertLessEqual(max(used.values()), 2)
                        prior = state
                    count += 1
        self.assertEqual(count, 408)


if __name__ == '__main__':
    unittest.main()
