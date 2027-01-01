"""Tests of scripts/release_licences.py."""
import tempfile
import unittest
from pathlib import Path

import release_licences as r


class Licences(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for name in "LICENSE-APACHE", "LICENSE-MIT":
            (self.root / name).write_text(f"our {name}")

    def package(self, name: str, *files: str, own: bool = False) -> dict:
        folder = self.root / name
        folder.mkdir()
        for file in files:
            (folder / file).write_text(f"{file} of {name}")
        return {"id": name, "name": name, "version": "1.0.0", "license": "MIT", "source": None if own else "registry",
                "manifest_path": str(folder / "Cargo.toml")}

    def test_only_what_is_in_the_program(self) -> None:
        names = ["app", "other", "used", "deep", "test-only", "build-only"]
        packages = [self.package(n, own=n in ("app", "other")) for n in names]

        def dep(name: str, kind: "str | None") -> dict:
            return {"pkg": name, "dep_kinds": [{"kind": kind}]}

        deps = {"app": [dep("used", None), dep("test-only", "dev"), dep("build-only", "build")],
                "used": [dep("deep", None)]}
        metadata = {"packages": packages, "workspace_members": ["app", "other"],
                    "resolve": {"nodes": [{"id": n, "deps": deps.get(n, [])} for n in names]}}
        self.assertEqual([p["name"] for p in r.shipped(metadata, ["app"])], ["app", "deep", "used"])
        with self.assertRaises(SystemExit):
            r.shipped(metadata, ["used"])

    def test_the_text(self) -> None:
        text = r.licences([self.package("lib", "LICENSE-MIT", "COPYING", "README.md"), self.package("app", own=True)], self.root, self.root)
        for part in "our LICENSE-MIT", "our LICENSE-APACHE", "lib 1.0.0: MIT", "Rich Felker", "LICENSE-MIT of lib", "COPYING of lib":
            self.assertIn(part, text)
        self.assertNotIn("README", text)
        self.assertNotIn(str(self.root), text)

    def test_another_c_library_stops_it(self) -> None:
        r.check_musl(b"GCC: (GNU) 9.4.0\0\x011.2.5\0y")
        for library in b"", b"1.2.6\0", b"1.2.5\0\x011.2.6\0", b"11.2.5\0", b"1.2.5":
            with self.subTest(library=library), self.assertRaisesRegex(SystemExit, "not 1.2.5"):
                r.check_musl(library)

    def test_a_library_without_a_licence_file_stops_it(self) -> None:
        with self.assertRaisesRegex(SystemExit, "bare 1.0.0 comes without a licence file"):
            r.licences([self.package("bare", "README.md")], self.root, self.root)

    def test_a_link_as_a_licence_file_stops_it(self) -> None:
        part = self.package("linked", "LICENSE-MIT")
        (self.root / "private").write_text("text of this machine")
        (self.root / "linked/COPYING").symlink_to(self.root / "private")
        with self.assertRaisesRegex(SystemExit, "a licence file of linked 1.0.0 is a link"):
            r.licences([part], self.root, self.root)
        (self.root / "private").unlink()
        with self.assertRaisesRegex(SystemExit, "a licence file of linked 1.0.0 is a link"):
            r.licences([part], self.root, self.root)

    def test_a_library_from_elsewhere_stops_it(self) -> None:
        """Cargo's settings, in a folder above or in the environment, can replace the source of the libraries."""
        with self.assertRaisesRegex(SystemExit, "lib 1.0.0 is not a fresh download"):
            r.licences([self.package("lib", "LICENSE-MIT")], self.root, self.root / "cargo/registry/src")
        # One from a folder that `paths` names has no source, like our own crates.
        with self.assertRaisesRegex(SystemExit, "sha3 1.0.0 is not a fresh download"):
            r.licences([self.package("sha3", "LICENSE-MIT", own=True)], self.root / "src", self.root)


if __name__ == "__main__":
    unittest.main()
