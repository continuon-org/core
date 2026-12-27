"""Tests for the bill of materials of the Aegis release APK (scripts/aegis_sbom.py)."""
import json
import re
import sys
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import aegis_sbom as sbom  # noqa: E402

LOCK = """
[[package]]
name = "own"
version = "0.1.0"

[[package]]
name = "k"
version = "1.0.0"
checksum = "aa"

[[package]]
name = "macro"
version = "2.0.0"
checksum = "bb"
"""
METADATA = """<verification-metadata xmlns="https://schema.gradle.org/dependency-verification"><components>
<component group="g" name="lib" version="3"><artifact name="lib-3-all.jar"><sha256 value="a"/></artifact><artifact name="lib-3.pom"><sha256 value="p"/></artifact><artifact name="lib-3.jar"><sha256 value="j"/></artifact></component>
<component group="g" name="tool" version="4"><artifact name="tool-4.pom"><sha256 value="q"/></artifact></component>
<component group="g" name="empty" version="5"/>
<component group="g" name="native" version="6"><artifact name="native-6-linux.jar"><sha256 value="n"/></artifact><artifact name="native-6.pom"><sha256 value="r"/></artifact></component>
<component group="g" name="droid" version="7"><artifact name="droid-7.aar"><sha256 value="d"/></artifact><artifact name="droid-7.pom"><sha256 value="s"/></artifact></component>
</components></verification-metadata>"""


class Sbom(unittest.TestCase):
    def test_crates(self):
        own, k, macro = ("own", "0.1.0", True), ("k", "1.0.0", False), ("macro", "2.0.0", False)
        out = {c["name"]: c for c in sbom.crates(LOCK, {own, k}, {own, k, macro})}
        self.assertEqual({n: c["scope"] for n, c in out.items()}, {"own": "required", "k": "required", "macro": "excluded"})
        self.assertEqual((out["k"]["hashes"], out["k"]["purl"]), ([{"alg": "SHA-256", "content": "aa"}], "pkg:cargo/k@1.0.0"))
        self.assertNotIn("purl", out["own"])
        for inside, every in (({k}, {own}), (set(), {("own", "0.1.0", False)})):  # not built, and published but without a hash
            with self.assertRaises(SystemExit):
                sbom.crates(LOCK, inside, every)

    def test_maven(self):
        out = {c["name"]: c for c in sbom.maven(METADATA, {"g:lib:3"})}
        self.assertEqual({n: (c["scope"], c.get("hashes", [{}])[0].get("content")) for n, c in out.items()},
                         {"lib": ("required", "j"), "tool": ("excluded", "q"), "empty": ("excluded", None), "native": ("excluded", "n"), "droid": ("excluded", "d")})
        # An address without a type means the plain jar.
        self.assertEqual({n: c["purl"] for n, c in out.items()}, {
            "lib": "pkg:maven/g/lib@3", "tool": "pkg:maven/g/tool@4?type=pom", "empty": "pkg:maven/g/empty@5",
            "native": "pkg:maven/g/native@6?classifier=linux", "droid": "pkg:maven/g/droid@7?type=aar"})
        for shipped in ({"g:lib:4"}, {"g:empty:5"}):
            with self.assertRaises(SystemExit):
                sbom.maven(METADATA, shipped)

    def test_cargo_tree(self):
        text = "own v0.1.0 (/src/own)\nk v1.0.0\nk v1.0.0 (*)\nown v0.1.0 (/src/own) (*)\nm v2.0.0 (proc-macro)\n\n"
        with mock.patch.object(sbom.subprocess, "run", lambda *a, **k: mock.Mock(stdout=text)):
            self.assertEqual(sbom.tree("normal"), {("own", "0.1.0", True), ("k", "1.0.0", False), ("m", "2.0.0", False)})
        with mock.patch.object(sbom.subprocess, "run", lambda *a, **k: mock.Mock(stdout="something else")):
            with self.assertRaises(SystemExit):
                sbom.tree("normal")

    def test_the_tools_are_the_pinned_ones(self):
        out = {c["name"]: c for c in sbom.tools()}
        env, gradle = ((sbom.ANDROID / f).read_text() for f in ("release-toolchain.env", "gradle.sh"))
        for name, text in (("rust", env), ("android-ndk", env), ("gradle", gradle)):
            digest = out[name]["hashes"][0]["content"]
            self.assertRegex(digest, "^[0-9a-f]{64}$")
            self.assertIn(digest, text)
            self.assertTrue(re.search(rf"(?i)version={re.escape(out[name]['version'])}$", text, re.M), name)
        # Both have code of their own that is linked into the app.
        self.assertEqual({n for n, c in out.items() if c["scope"] == "required"}, {"rust", "android-ndk"})
        for name in ("jdk", "android-platform"):
            self.assertIn("Not pinned by hash", out[name]["description"])

    def test_the_names_the_release_gate_uses(self):
        parts = sbom.crates(LOCK, {("k", "1.0.0", False)}, {("k", "1.0.0", False), ("own", "0.1.0", True), ("macro", "2.0.0", False)})
        data = sbom.bom("a" * 64, parts + sbom.maven(METADATA, {"g:lib:3"}) + sbom.tools())
        self.assertEqual(sbom.in_app(json.loads(json.dumps(data))), ({"k@1.0.0", "macro@2.0.0"}, {"g:lib:3"}))
        self.assertEqual(data["metadata"]["component"]["hashes"][0]["content"], "a" * 64)
        refs = [c["bom-ref"] for c in data["components"]]
        self.assertEqual(len(refs), len(set(refs)))


if __name__ == "__main__":
    unittest.main()
