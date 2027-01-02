"""Use synthetic APK layout fixtures, not a device or signing key."""
import hashlib
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compare_aegis_install import Mismatch, check  # noqa: E402
from test_verify_aegis_apk import signed, unsigned  # noqa: E402


class CompareInstall(unittest.TestCase):
    def setUp(self):
        self.own = unsigned()
        self.apk = signed(self.own)
        self.report = dict(ref="refs/heads/main", ready=True, passed=True, security_review={"covers": True},
                           unsigned_sha256=hashlib.sha256(self.own).hexdigest(),
                           apk_sha256=hashlib.sha256(self.apk).hexdigest())

    def test_matching_files(self):
        check(self.report, self.own, self.apk)

    def test_absent_or_other_evidence(self):
        for field in self.report:
            with self.subTest(field=field), self.assertRaises(Mismatch):
                check({k: v for k, v in self.report.items() if k != field}, self.own, self.apk)
        for delta in (dict(ref="refs/heads/other"), dict(ready="true"), dict(passed=False),
                      dict(security_review={"covers": False})):
            with self.subTest(delta=delta), self.assertRaises(Mismatch):
                check(self.report | delta, self.own, self.apk)

    def test_same_code_different_signed_file(self):
        with self.assertRaisesRegex(Mismatch, "installed"):
            check(self.report, self.own, signed(self.own, padding=bytes(90)))

    def test_changed_rebuild_even_if_both_digests_match(self):
        other = unsigned((("classes.dex", b"other"),))
        with self.assertRaisesRegex(Mismatch, "unsigned"):
            check(self.report, other, self.apk)
        with self.assertRaisesRegex(Mismatch, "files inside"):
            check(self.report | dict(unsigned_sha256=hashlib.sha256(other).hexdigest()), other, self.apk)
