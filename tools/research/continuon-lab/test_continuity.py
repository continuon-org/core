import concurrent.futures
from itertools import product
import json
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest

import continuity as c
import continuity_reader as reader


class ContinuityTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.db = self.root/"rights.db"
        self.cp, self.paths, self.trace = c.turnover(self.root)
        self.r = (self.root/"owners"/"0").read_bytes()

    def test_profiles_and_schedule(self):
        out = c.demo()
        self.assertEqual(out["profiles"], 64)
        self.assertEqual([t["surviving"] for t in self.trace], [6]*4)
        self.assertEqual(out["failed_2_7"][-1]["surviving"], 5)
        self.assertEqual(out["repeat_refusals"], 384)

    def test_corruption_shortage_and_duplicate(self):
        for paths in [self.paths[:5], self.paths[:5]+self.paths[:1]]:
            with self.assertRaises(ValueError):
                reader.restore(self.db, paths, self.cp)
        p = self.paths[0]
        piece = json.loads(p.read_bytes())
        piece["data"][0] = (piece["data"][0]+1) % 257
        p.write_bytes(c.pack(piece))
        with self.assertRaises(ValueError):
            reader.restore(self.db, self.paths[:6], self.cp)
        self.assertFalse(self.db.exists())

    def test_successor_only_process(self):
        shutil.copyfile(reader.__file__, self.root/"client.py")
        # Keep only two replacement hosts and the original owner envelope.
        for n in "GH":
            shutil.rmtree(self.root/n)
        (self.root/"cp").write_bytes(c.pack(self.cp))
        code = """
import client, json
from pathlib import Path
client.restore("db", Path(".").glob("[IJ]/*.json"), json.loads(Path("cp").read_bytes()))
print(client.exercise("db", Path("owners/0").read_bytes(), "owner0", "successor"))
"""
        result = subprocess.check_output([sys.executable, "-E", "-S", "-c", code],
                                         cwd=self.root, text=True)
        self.assertEqual(result.strip(), "True")

    def test_shared_domain_loss_after_turnover(self):
        # Label independent domains in order of first appearance. For example,
        # 0,0,1,1 means G/H go out together and I/J go out together.
        hosts = "GHIJ"
        self.assertEqual(self.trace[-1]["after"], dict.fromkeys(hosts, 3))
        layouts = restored = refused = 0
        for labels in product(range(4), repeat=4):
            if tuple(dict.fromkeys(labels)) != tuple(range(len(set(labels)))):
                continue
            layouts += 1
            for failed in set(labels):
                with self.subTest(layout=labels, failed=failed):
                    lost = {h for h, label in zip(hosts, labels) if label == failed}
                    paths = [p for p in self.paths if p.parent.name not in lost]
                    db = self.root / f"history-{layouts}-{failed}.db"
                    # Three pieces per host. At least two hosts must remain.
                    if len(lost) > 2:
                        with self.assertRaisesRegex(ValueError, "fewer than six"):
                            reader.restore(db, paths, self.cp)
                        self.assertFalse(db.exists())
                        refused += 1
                    else:
                        reader.restore(db, paths, self.cp)
                        self.assertTrue(reader.exercise(db, self.r, "owner0", "local"))
                        self.assertFalse(reader.exercise(db, self.r, "owner0", "successor"))
                        restored += 1
        # 1 + 7 + 6 + 1 partitions; 1 + 14 + 18 + 4 single-domain failures.
        # The four triples and one group of four leave too few pieces.
        self.assertEqual((layouts, restored, refused), (15, 32, 5))

    def test_racing_choices_and_reopen(self):
        reader.restore(self.db, self.paths, self.cp)
        stale = c.pack(dict(json.loads(self.r), version=0))
        self.assertFalse(reader.exercise(self.db, stale, "owner0", "local"))
        self.assertFalse(reader.exercise(self.db, self.r, "owner1", "local"))
        with concurrent.futures.ThreadPoolExecutor(2) as pool:
            results = list(pool.map(lambda d: reader.exercise(self.db, self.r, "owner0", d),
                                    ("local", "successor")))
        self.assertEqual(sum(results), 1)
        with self.assertRaises(sqlite3.OperationalError):
            reader.restore(self.db, self.paths, self.cp)
        self.assertFalse(reader.exercise(self.db, self.r, "owner0", "local"))
        self.assertEqual((self.root/"owners"/"0").read_bytes(), self.r)
