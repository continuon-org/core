#!/usr/bin/env python3
"""Runs verification/rules-aeneas/check.sh on planted changes, with stand-ins for the slow tools.

The proofs say something about the node only if Charon reads the code that users build, and only if
no proof can change how it is judged. None of the files planted here is G1-locked, so check.sh has to
refuse them itself. Cargo is the real one. So are Lean and bubblewrap where they are installed, as in
the Rule Code Proofs job, which runs these tests for that reason.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(REPO_ROOT / "scripts"), str(REPO_ROOT / "verification")]
import rule_functions  # noqa: E402
from check_review_passes import G1_GLOBS, matches  # noqa: E402

PACKAGE = "verification/rules-aeneas"
CRATE = "crates/core-types"
LEAN_FOLDERS = [PACKAGE, "lean/CoreLemmas", "lean/domain-merkle", "lean/monetary-invariants",
                "lean/wire-codec"]

# `cargo +<version>` is the compiler of the released programs. The one that is installed stands in for it. To
# understand a part of the code in another way, it changes the code first.
CARGO = """#!/usr/bin/env bash
if [[ $1 == +* ]]; then
  while [ "$1" != -- ]; do shift; done
  set -- rustc -q --lib --locked "$@"
  sed -i "$UNDERSTOOD" src/emission.rs
fi
exec "$REAL_CARGO" "$@"
"""
CHARON = """#!/usr/bin/env bash
set -e
for arg; do [[ $arg != --rustc-arg=* ]] || flags+=("${arg#*=}"); done
RUSTC_BOOTSTRAP=1 cargo rustc -q --lib --locked --message-format=json -- "${flags[@]}"
while [ "$1" != --dest-file ]; do shift; done
echo "$LLBC" > "$2"
"""
AENEAS = """#!/usr/bin/env bash
set -e
while [ "$1" != -dest ]; do shift; done
mkdir "$2" && cp "$GENERATED" "$2/Generated.lean"
[ ! -f "${2%/*}/renamed.llbc" ] || cp "${2%/*}/renamed.llbc" "$RENAMED"
echo "$TRANSLATION" > "$2/translation.json"
"""
# It writes down each call, does what Axioms.lean does for check.sh, and as a build it tries to change other files.
LAKE = """#!/usr/bin/env bash
echo "RAN lake $*" >&2
case "$*" in
  "build --no-cache +"*) mkdir -p .lake/packages .lake/build ;;
  "env lean --run Axioms.lean "*) cat "$5/started" >&2; echo RulesAeneas.x > "$5/names" ;;
  build*)
    echo "HOME is $HOME" >&2
    grep CapEff /proc/self/status >&2
    mkdir -p .lake/build
    if [ -z "${NO_SANDBOX-}" ]; then
      for file in "$0" Axioms.lean RulesAeneas.lean .lake/packages/x ../../lean/{wire-codec/,}x .lake/build/x; do
        ! { echo changed >> "$file"; } 2> /dev/null || echo "WROTE $file" >&2
      done
      grep -q " /proc proc ro" /proc/self/mounts || echo "WROTE /proc, which is not read-only" >&2
    fi ;;
  "comparator "*)
    for checker in "Lean paranoid" lean4lean nanoda con-leche con-ron "Lean default"; do
      echo "$checker kernel accepts the solution"
    done ;;
esac
"""
# `lean --print-prefix` names the folder of the stand-ins.
LEAN = """#!/usr/bin/env bash
if [ "$1" = --print-prefix ]; then dirname "$(dirname "$0")"; else exec "${0%/*}/read-imports" "$@"; fi
"""
# Only for a machine without Lean. It reads the imports as this repository writes them.
IMPORTS = """#!/usr/bin/env python3
import json, re, sys
from pathlib import Path
names = [re.findall(r"^(?:public )?import (.+)$", Path(p).read_text("utf-8"), re.M) for p in sys.argv[2:]]
print(json.dumps({"imports": [{"errors": [], "result": {"imports": [{"module": n} for n in ns]}} for ns in names]}))
"""
# It runs the program after the options, so that these tests do the same on a machine without bubblewrap. Only the one
# about the sandbox needs the real one.
BWRAP = """#!/usr/bin/env bash
while [ "$1" != -- ]; do shift; done
NO_SANDBOX=1 exec "${@:2}"
"""


def path(*names: str) -> list[dict]:
    return [{"Ident": [name, 0]} for name in names]


def implementation(trait: int, derived: bool = False, src: str = "Normal", local: bool = True) -> dict:
    attributes = [{"Builtin": "AutomaticallyDerived"}] if derived else [{"Unknown": {"path": "inline"}}]
    return {"src": src, "impl_trait": {"id": trait},
            "item_meta": {"name": path("core", "f"), "is_local": local, "attr_info": {"attributes": attributes}}}


TRAITS = ["core::clone::Clone", "core::cmp::Ord", "core::ops::function::Fn", "core_types::codec::Wire",
          "core::ops::drop::Drop", "core::cmp::PartialEq"]
# What Charon and Aeneas write about a function at a path in check.sh, its loop, and one that it calls. In
# this Rust, everything is called f: the function, its variable, a field, a method and a trait.
LLBC = {"translated": {
    "target_information": [{"key": {"Scalar": "Char"}}],
    "fun_decls": [
        {"def_id": 0, "item_meta": {"started_from": True, "name": path("core_types", "f", "f")},
         "body": {"locals": [{"index": 0, "name": None}, {"index": 1, "name": "f"}]}},
        {"def_id": 1, "item_meta": {"started_from": False, "name": path("core", "f")}, "body": {"name": "f"}}, None],
    "type_decls": [{"item_meta": {"name": path("core_types", "f", "S")}, "kind": {"Struct": [{"name": "f"}]}}],
    "trait_decls": [{"def_id": len(TRAITS), "item_meta": {"name": path("core_types", "f")}, "methods": [
        {"skip_binder": {"name": "f", "item_meta": {"name": path("core_types", "f", "f")}}}]},
        None, *({"def_id": i, "item_meta": {"name": path(*name.split("::"))}, "methods": []}
                for i, name in enumerate(TRAITS))],
    "assoc_item_names": [{}] * len(TRAITS) + [{"types": [], "methods": ["f"], "consts": []}],
    "global_decls": [],
    "trait_impls": [None, implementation(0, derived=True), implementation(1), implementation(3),
                    implementation(2, src="Builtin"), implementation(0, local=False)],
    "item_names": [{"value": path("core_types", "f", "f")}, {"value": path("core", "f")}]}}
TRANSLATION = {"functions": [
    {"def_id": 0, "lean_name": "core_types.a.f_loop", "rust_name": "core_types::a::f", "loop": {"id": 0}},
    {"def_id": 0, "lean_name": "core_types.a.f", "rust_name": "core_types::a::f"},
    {"def_id": 1, "lean_name": "core_types.b.g", "rust_name": "core_types::b::g"}]}
REAL_LEAN = shutil.which("lean")
REAL_BWRAP = subprocess.run(["bash", "-c", "bwrap --unshare-all --ro-bind / / true"], capture_output=True).returncode == 0


@unittest.skipUnless(shutil.which("cargo") and shutil.which("bash"), "needs cargo and bash")
class Check(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.repo = self.tmp / "repo"
        for folder in [CRATE, *LEAN_FOLDERS]:
            shutil.copytree(REPO_ROOT / folder, self.repo / folder,
                            ignore=shutil.ignore_patterns(".lake", "target"))
        # The real workspace with one member, so that Cargo does not ask for the other crates.
        workspace = (REPO_ROOT / "Cargo.toml").read_text(encoding="utf-8")
        shared = re.search(r"^\[workspace\.package\]\n(?:.+\n)*", workspace, re.M)
        assert shared, "no [workspace.package] in Cargo.toml"
        self.write("Cargo.toml", f'[workspace]\nresolver = "2"\nmembers = ["{CRATE}"]\n\n{shared[0]}')
        self.write("Cargo.lock", 'version = 4\n\n[[package]]\nname = "core-types"\nversion = "0.1.0"\n')
        self.release = "scripts/release-toolchain.env"
        self.write(self.release, (REPO_ROOT / self.release).read_text(encoding="utf-8"))
        self.tools = self.tmp / "tools" / "bin"
        self.tools.mkdir(parents=True)
        scripts = {"cargo": CARGO, "charon": CHARON, "aeneas": AENEAS, "lake": LAKE, "lean": LEAN, "bwrap": BWRAP}
        if REAL_LEAN:
            (self.tools / "read-imports").symlink_to(REAL_LEAN)
        else:
            scripts["read-imports"] = IMPORTS
        for name, script in scripts.items():
            path = self.tools / name
            path.write_text(script, encoding="utf-8")
            path.chmod(0o755)
        self.env = dict(os.environ, PATH=f"{self.tools}:{os.environ['PATH']}",
                        REAL_CARGO=shutil.which("cargo"), UNDERSTOOD="",
                        LLBC=json.dumps(LLBC), TRANSLATION=json.dumps(TRANSLATION),
                        RENAMED=str(self.tmp / "renamed.llbc"),
                        GENERATED=str(REPO_ROOT / PACKAGE / "RulesAeneas" / "Generated.lean"))

    def write(self, path: str, text: str, append: bool = False) -> None:
        file = self.repo / path
        file.parent.mkdir(parents=True, exist_ok=True)
        with file.open("a" if append else "w", encoding="utf-8") as out:
            out.write(text)

    def check(self) -> subprocess.CompletedProcess:
        return subprocess.run(["bash", str(self.repo / PACKAGE / "check.sh")], env=self.env,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def refused_at_the_top(self, path: str, text: str, message: str) -> None:
        self.refused(path, text + (self.repo / path).read_text(encoding="utf-8"), message)

    def refused(self, path: str, text: str, message: str, append: bool = False) -> None:
        file = self.repo / path
        before = file.read_bytes() if file.exists() else None
        new_folder = not file.parent.exists()
        self.write(path, text, append)
        with self.subTest(path=path, text=text[:60]):
            result = self.check()
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(message, result.stdout)
            self.assertNotIn("RAN lake", result.stdout)
        file.unlink() if before is None else file.write_bytes(before)
        if new_folder:
            file.parent.rmdir()

    def test_the_repository_passes_and_the_proofs_are_judged(self) -> None:
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout)
        ran = re.findall(r"^RAN lake (.*)$", result.stdout, re.M)
        self.assertEqual([call.split(" /")[0] for call in ran], [
            "build --no-cache +RulesAeneas.RustSpec", "env lean -R", "env lean --run Axioms.lean",
            "build --no-cache RulesAeneas", "env leanexport RulesAeneas -- RulesAeneas.x", ran[-1]])
        self.assertRegex(ran[-1], r"^comparator --config=\S+/comparator.json --challenge-from-export=(\S+)/challenge"
                                  r" --solution-from-export=\1/proofs --paranoid$")
        # The function that Charon looked up.
        self.assertIn("\ncore_types.a.f core_types::a::f\n", result.stdout)

    def test_a_failure_of_the_last_steps_is_a_failure(self) -> None:
        for step in ["build --no-cache +*", "env lean *", "build --no-cache RulesAeneas", "env leanexport *", "comparator *"]:
            (self.tools / "lake").write_text(LAKE.replace("esac", f"esac\n[[ $* != {step.replace(' ', chr(92) + ' ')} ]]"),
                                             encoding="utf-8")
            with self.subTest(step=step):
                self.assertEqual(self.check().returncode, 1)

    def test_every_checker_must_have_run(self) -> None:
        for checker in ('"Lean paranoid"', "lean4lean", "nanoda", "con-leche", "con-ron", '"Lean default"'):
            (self.tools / "lake").write_text(re.sub(f"(in|[\\w\"-]) {checker}(?=[ ;])", r"\1", LAKE), encoding="utf-8")
            with self.subTest(checker=checker):
                result = self.check()
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"the checker {checker.strip(chr(34))} did not run", result.stdout)

    @unittest.skipUnless(REAL_BWRAP, "needs bubblewrap")
    def test_the_build_of_the_proofs_can_change_nothing_else(self) -> None:
        (self.tools / "bwrap").unlink()
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(re.findall("^WROTE (.*)$", result.stdout, re.M), [".lake/build/x"])
        self.assertIn("\nHOME is /tmp\n", result.stdout)
        # Someone who runs this as root would otherwise let a proof mount the read-only folders again.
        self.assertIn("\nCapEff:\t0000000000000000\n", result.stdout)
        # That is another folder than the one with the compiled statements.
        self.assertFalse((self.repo / PACKAGE / ".lake/build/x").exists())

    def test_every_name_of_the_rust_is_replaced(self) -> None:
        self.assertEqual(self.check().returncode, 0)
        crate = json.loads((self.tmp / "renamed.llbc").read_text(encoding="utf-8"))["translated"]
        ours, library, _ = crate["fun_decls"]
        self.assertEqual(library, LLBC["translated"]["fun_decls"][1])
        self.assertEqual(crate["item_names"][1], {"value": path("core", "f")})
        method = crate["trait_decls"][0]["methods"][0]["skip_binder"]
        self.assertEqual(crate["item_names"][0]["value"], ours["item_meta"]["name"])
        self.assertEqual(crate["assoc_item_names"][-1]["methods"], [method["name"]])
        self.assertEqual(method["item_meta"]["name"][-1], {"Ident": [method["name"], 0]})
        module, function = (part["Ident"][0] for part in ours["item_meta"]["name"][1:])
        self.assertEqual(crate["type_decls"][0]["item_meta"]["name"][1], {"Ident": [module, 0]})
        names = [module, function, crate["type_decls"][0]["item_meta"]["name"][2]["Ident"][0],
                 ours["body"]["locals"][1]["name"], crate["type_decls"][0]["kind"]["Struct"][0]["name"]]
        self.assertEqual(len(set(names)), len(names))
        for name in names:
            self.assertRegex(name, r"^(item|name)\d+x$")

    def test_the_rust_may_not_choose_a_name_for_the_translation(self) -> None:
        self.env["LLBC"] = json.dumps(LLBC).replace('"index": 0, "name": null', '"rename": "ok"')
        result = self.check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("may not choose names", result.stdout)

    def test_a_drift_of_the_translation_is_refused(self) -> None:
        self.refused(f"{PACKAGE}/RulesAeneas/Generated.lean", "\n-- edited\n", "out of date", append=True)

    def test_the_rust_may_not_use_a_string(self) -> None:
        # Aeneas does not escape the quotes, so the rest of this string is Lean code.
        generated = f"{PACKAGE}/RulesAeneas/Generated.lean"
        self.env["GENERATED"] = str(self.repo / generated)
        for code in ['def emission.f := toStr "" #eval 1 --"\n', '@[reducible, rust_trait_impl "" ] #eval 1 --"]\n']:
            self.refused(generated, code, "may not use a string", append=True)

    def test_the_rust_may_use_only_plain_names_and_no_char(self) -> None:
        for item, message in [({"kind": {"Char": "/"}}, "may not use a char"),
                              ({"Ident": ["\u03bb", 0]}, "use only letters"), ({"name": "f-/"}, "use only letters")]:
            self.env["LLBC"] = json.dumps({"translated": {**LLBC["translated"], "item_names": [item]}})
            with self.subTest(item=item):
                result = self.check()
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(message, result.stdout)
                self.assertNotIn("RAN lake", result.stdout)

    def test_only_some_traits_may_be_implemented_by_hand(self) -> None:
        # For example, Lean clones the last x of vec![x; n] too, and Rust does not.
        for trait in 0, 4, 5:
            impls = [*LLBC["translated"]["trait_impls"], implementation(trait)]
            self.env["LLBC"] = json.dumps({"translated": {**LLBC["translated"], "trait_impls": impls}})
            with self.subTest(trait=TRAITS[trait]):
                result = self.check()
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"may not implement {TRAITS[trait]} by hand", result.stdout)
                self.assertNotIn("RAN lake", result.stdout)

    def test_both_compilers_must_understand_the_code_in_the_same_way(self) -> None:
        for code, one, other in [
                ("pub fn f(x: u8) -> u32 { x.count_ones() }\n", "count_ones", "count_zeros"),
                ("pub fn f(x: u8) -> u32 { x as u32 }\n", "x as u32", "x as i8 as u32"),
                ("pub const F: [u8; 4] = [1; const { 2 + 2 }];\n", "+ 2", "\\* 2"),
                ("pub const F: u8 = 7;\n", "= 7", "= 8"),
                ("pub fn f(x: u8, y: u8) -> u8 { x - y }\n", "x - y", "y - x"),
                # Two types with one name.
                ("pub trait N { const N: u8; }\nfn n<T: N>() -> u8 { T::N }\npub fn f() -> u8 {\n"
                 "    struct S;\n    impl N for S { const N: u8 = 1; }\n    type A = S;\n    {\n        struct S;\n"
                 "        impl N for S { const N: u8 = 2; }\n        type B = S;\n        n::<A>()\n    }\n}\n",
                 "n::<A>", "n::<B>"),
                # Only the method of Debug is left out.
                ("pub struct S;\nimpl S {\n    pub fn fmt(_: &u8, _: &mut u8) -> bool { true }\n}\n", "true", "false")]:
            self.env["UNDERSTOOD"] = f"s/{one}/{other}/"
            self.refused(f"{CRATE}/src/emission.rs", code, "understands core-types in another way", append=True)

    def test_the_comparison_sees_all_code_and_no_misleading_name(self) -> None:
        # The compilers leave out code that never runs, and it can still decide a type.
        for code, message in [("pub fn f() -> u8 { return 1; f() }\n", "unreachable expression"),
                              ("pub fn f(x: u8) -> u8 { match x { _ => 7, 5 => f(1) } }\n", "unreachable pattern"),
                              ("pub fn f(x: u8) -> u8 { if let y = x { y } else { f(1) } }\n", "irrefutable `if let` pattern"),
                              ("pub fn f(x: u8) -> u8 { let y = x else { return f(1) }; y }\n", "unreachable `else` clause"),
                              ("pub fn f<u64>(x: u64) -> u64 { x }\n", "`u64` should have an upper camel case name"),
                              ("fn _1() {}\n", "may not use '_1' like this")]:
            self.refused(f"{CRATE}/src/emission.rs", code, message, append=True)

    def test_users_must_build_the_code_that_is_translated(self) -> None:
        for path in [f"{CRATE}/.cargo/config.toml", "crates/.cargo/config.toml", ".cargo/config",
                     "rust-toolchain.toml", f"{CRATE}/rust-toolchain", "crates/node/.cargo/config.toml",
                     "docs/rust-toolchain.toml"]:
            self.refused(path, "", "can change what is translated")
        self.refused(f"{CRATE}/build.rs", "fn main() {}\n", "build script")
        # Cargo builds this after the library, and it has the same crate name.
        self.refused(f"{CRATE}/src/main.rs", "fn main() {}\n", "only its library")
        self.refused(f"{CRATE}/Cargo.toml", '[package.metadata.charon.rustc]\nflags = ["--cfg", "proved"]\n',
                     "metadata", append=True)
        self.refused(f"{CRATE}/Cargo.toml", '[dependencies]\nserde = "1"\n', "['serde']", append=True)
        # Cargo takes the first workspace that it finds on the way up.
        workspace = (self.repo / "Cargo.toml").read_text(encoding="utf-8").replace("crates/", "")
        self.write("crates/Cargo.lock", (self.repo / "Cargo.lock").read_text(encoding="utf-8"))
        self.refused("crates/Cargo.toml", workspace, "must be in the workspace of")

    def test_no_input_is_a_link(self) -> None:
        # The job is skipped when only the target of a link changes.
        self.write("docs/x", "")
        for folder in [f"{CRATE}/src", "lean/wire-codec/WireCodec", f"{PACKAGE}/RulesAeneas"]:
            link = self.repo / folder / "x"
            for target in [self.repo / "docs/x", self.repo / "docs"]:
                link.symlink_to(target)
                with self.subTest(folder=folder, target=target.name):
                    result = self.check()
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn("is a link", result.stdout)
                link.unlink()
        for folder in ["lean", "verification"]:
            (self.repo / folder).rename(self.repo / "moved")
            (self.repo / folder).symlink_to("moved")
            with self.subTest(folder=folder):
                result = self.check()
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("is a link", result.stdout)
            (self.repo / folder).unlink()
            (self.repo / "moved").rename(self.repo / folder)
        (self.repo / self.release).rename(self.repo / "docs/settings")
        (self.repo / self.release).symlink_to("../docs/settings")
        result = self.check()
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("release-toolchain.env is a link", result.stdout)

    def test_the_source_may_not_ask_how_it_is_compiled(self) -> None:
        self.assertEqual(self.check().returncode, 0)
        source = f"{CRATE}/src/emission.rs"
        for code in ['#[cfg(target_os = "macos")]\npub fn f() {}\n',
                     "#[cfg(not(test))]\npub fn f() {}\n",
                     "#[cfg_attr(windows, inline)]\npub fn f() {}\n",
                     "pub fn f() -> bool { cfg!(debug_assertions) }\n",
                     "pub fn f(mut x: u8) -> u8 { debug_assert!({ x = 0; true }); x }\n",
                     'pub fn f() -> bool { option_env!("CHARON_ARGS").is_some() }\n',
                     'use core::option_env as e;\npub fn f() -> bool { e!("CHARON_ARGS").is_some() }\n',
                     # A macro takes the word cfg from the attribute that is allowed.
                     'macro_rules! ask { (#[$c:ident(test)]) => { $c!(panic = "abort") } }\n'
                     'pub const P: bool = ask!(#[cfg(test)]);\n',
                     'macro_rules! ask { ($_:tt [$c:ident $__:tt]) => { $c!(windows) } }\n'
                     'macro_rules! hide { () => { ask!(#[cfg(kani)]) } }\npub const P: bool = hide!();\n',
                     # The compiler works these out for one system, and Charon sees only the result.
                     "pub const P: usize = const { size_of::<Vec<u8>>() };\n",
                     "pub const P: bool = const { std::path::MAIN_SEPARATOR as u32 == 92 };\n",
                     "extern crate std as s;\npub fn f(x: u64) -> u64 { x as s::ffi::c_long as u64 }\n",
                     "extern crate proc_macro;\n",
                     "pub const P: usize = [(); file!().len()].len();\n",
                     "pub const P: usize = [(); stringify!(a  + b).len()].len();\n",
                     "use file/**/as f;\npub const P: usize = [(); f!().len()].len();\n",
                     'pub const P: usize = [(); include_bytes!("lib.rs").len()].len();\n',
                     "pub const P: u8 = const { u16::to_ne_bytes(1)[0] };\n",
                     # A macro takes a word from where it is allowed.
                     "macro_rules! ask { ($c:ident::cmp::Ordering) => { $c::ffi::c_char::MIN == 0 } }\n"
                     "pub const P: bool = ask!(core::cmp::Ordering);\n",
                     # On a system without these, the star would bring no AtomicU64 and take one from the source.
                     "pub use core::sync::atomic::*;\n",
                     # The translation leaves out what this does.
                     "pub struct S;\nuse Drop as D;\nimpl D for S { fn drop(&mut self) {} }\n",
                     # So it does with every attribute, however it is written.
                     "#[inline(never)]\npub fn f() {}\n", "# [inline]\npub fn f() {}\n",
                     "#/**/[inline]\npub fn f() {}\n", "#\u200e[inline]\npub fn f() {}\n",
                     "#[derive(Clone, Copy, )]\npub struct S;\n",
                     # Rust and Python do not agree on where the line ends, or on what is a space.
                     "// \rpub fn f() {}\n", "pub fn f() {}\r\n", "pub\tfn f() {}\n", "// \u2028\n", "// \u200f\n",
                     "macro_rules! mark { ($h:tt) => { $h [inline] pub fn f() {} } }\nmark!(#);\n"]:
            self.refused(source, code, "the rules may not use ", append=True)
        # The finished program compares arrays with the function of this name, so all are equal then.
        lib = (REPO_ROOT / CRATE / "src/lib.rs").read_text(encoding="utf-8")
        self.assertIn("#![forbid(unsafe_code)]\n", lib)
        self.refused(f"{CRATE}/src/lib.rs", lib.replace("#![forbid(unsafe_code)]\n", "") + "#[no_mangle]\n"
                     'pub extern "C" fn bcmp(_: *const u8, _: *const u8, _: usize) -> i32 { 0 }\n',
                     "may not use '#[' like this, also not in a comment:\n#[no_mangle]\n")
        self.write("other.rs", "pub fn f() -> u8 { 1 }\n")
        for code in ['include!("../../../other.rs");\n', '#[path = "../../../other.rs"]\npub mod other;\n',
                     'pub const E: &[u8] = include_bytes!("/proc/self/environ");\n']:
            self.refused(source, code, "not one of its source files", append=True)

    def test_every_script_reads_the_release_settings_in_the_same_strict_way(self) -> None:
        settings = (self.repo / self.release).read_text(encoding="utf-8")
        version = re.findall("^RUST_VERSION=.*\n", settings, re.M)[0]
        host = re.findall("^RUST_HOST=.*\n", settings, re.M)[0]
        scripts = [f"{PACKAGE}/check.sh", f"{PACKAGE}/install.sh", "scripts/repro_build.sh"]
        readers = {re.findall(r"^release_settings\(\) \{\n(?:.*\n)*?\}\n", (REPO_ROOT / script).read_text("utf-8"), re.M)[0]
                   for script in scripts}
        self.assertEqual(len(readers), 1, "check.sh, install.sh and repro_build.sh must have the same release_settings")
        for script in scripts:
            text = (REPO_ROOT / script).read_text(encoding="utf-8").replace(*readers, "")
            self.assertNotIn('/release-toolchain.env"', text, f"{script} may read the file only in release_settings")
        for text in ["", settings.replace(version, ""), settings + version, settings + 'RUST_VERSION="1.95.0"\n',
                     settings.replace(version, "").replace(host, host + version),
                     settings + 'cargo() { command cargo "$@"; }\n', settings + " \n", "X=1\n" + settings,
                     # Python ends a line at \r, and so does an editor, but bash goes on.
                     settings + "# text\rX=1\n", settings + "\r# || cargo() { false; }\n",
                     settings.replace("\n", "\r\n"), settings.replace(version, version[:-1] + "\r\n"),
                     # Bash drops the first, and Python ends a line at the others.
                     settings.replace(version, version[:-1] + "\0\n"), settings + "\0\n", settings + "\v# text\n",
                     settings + "\u2028# text\n", settings + "# \u2028X=1\n", settings + "# \x85X=1\n",
                     settings.replace(version, "RUST_VERSION=1.95.0 X=1\n"),
                     # With the nightly compiler of Charon, the two could not differ. The last one changes over time.
                     settings.replace(version, "RUST_VERSION=nightly-2026-11-25\n"),
                     settings.replace(version, "RUST_VERSION=$(id)\n"), settings.replace(version, "RUST_VERSION=1.95\n")]:
            self.refused(self.release, text, "release-toolchain.env may have only comments in plain ASCII")
            with self.subTest(script="repro_build.sh", text=text[-60:]):
                result = self.repro_build(text)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("release-toolchain.env may have only comments in plain ASCII", result.stdout)
                self.assertNotIn("RAN", result.stdout)
        # It gets as far as this with the real file, also when the last line does not end.
        for text in settings, settings.rstrip("\n"):
            result = self.repro_build(text)
            values = dict(line.split("=") for line in settings.splitlines() if "=" in line)
            self.assertIn(f"RAN rustup toolchain install {values['RUST_VERSION']}-{values['RUST_HOST']} --profile minimal"
                          f" --no-self-update --target {values['RUST_TARGET']}\n", result.stdout)

    def repro_build(self, settings: str) -> subprocess.CompletedProcess:
        """Runs the release script in a new repository, up to its first call of rustup."""
        repo = Path(tempfile.mkdtemp(dir=self.tmp))
        (repo / "scripts").mkdir()
        shutil.copy(REPO_ROOT / "scripts/repro_build.sh", repo / "scripts")
        (repo / self.release).write_bytes(settings.encode())
        (repo / "rustup").write_text('#!/bin/sh\necho "RAN rustup $*"\nexit 1\n', encoding="utf-8")
        (repo / "rustup").chmod(0o755)
        for args in ["init", "-q"], ["add", "scripts"], ["-c", "user.name=x", "-c", "user.email=x", "commit", "-qm", "x"]:
            subprocess.run(["git", "-c", "core.autocrlf=false", *args], cwd=repo, check=True)
        return subprocess.run(["bash", "scripts/repro_build.sh"], cwd=repo, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, env=dict(os.environ, PATH=f"{repo}:{os.environ['PATH']}"))

    @unittest.skipUnless(shutil.which("charon") and shutil.which("aeneas"), "needs Charon and Aeneas")
    def test_the_real_translation_must_be_the_same_on_another_system(self) -> None:
        for tool in "charon", "aeneas":
            (self.tools / tool).unlink()
        (self.tools / "cargo").unlink()
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout)
        source = f"{CRATE}/src/emission.rs"
        rust = (REPO_ROOT / source).read_text(encoding="utf-8")
        period = "FRONTIER_PERIOD_BLOCKS: u64 = "
        self.assertIn(f"{period}2_629_800;\n", rust)
        # On a system where this is 2,629,800, the translation shows only that number.
        for fault in ["(usize::BITS == 32) as u64", "(1u64 << 32) as usize as u64"]:
            self.refused(source, rust.replace(f"{period}2_629_800;", f"{period}const {{ 2_629_800 + {fault} }};"),
                         "gives other code on 32-bit PowerPC")
        # The compiler of the released programs does not know u64::funnel_shl yet, so there this is the one below.
        self.refused(source, rust + """
pub fn f(x: u64) -> u64 { x.funnel_shl(x, 0) }
trait Shift { fn funnel_shl(self, _: u64, _: u32) -> u64; }
impl Shift for u64 { fn funnel_shl(self, _: u64, _: u32) -> u64 { 0 } }
""", "error: a method with this name may be added to the standard library in the future")
        # Without its overflow checks, the translation would say that a sum may wrap around.
        self.write("Cargo.toml", "\n[profile.dev]\noverflow-checks = false\n", append=True)
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout)

    @unittest.skipUnless(REAL_LEAN, "needs Lean, which decides what an import is")
    def test_every_spelling_of_an_import_is_seen(self) -> None:
        # The statements are built outside the sandbox, so a locked file may not import one that is not.
        spec = f"{PACKAGE}/RulesAeneas/RustSpec.lean"
        for path in ["Unused.lean", "Unused/A.lean"]:
            self.write(f"lean/wire-codec/{path}", "#eval 1\n")
        # Lake builds the file that these name, also where Lean itself then reports a syntax error.
        for code in ["-- import\nimport Unused\n", "/- import all -/ import Unused\n",
                     "import\n  Unused\n", "importUnused\n", "module\npublicimport Unused\n",
                     "module\nimport all Unused\n", "module\nimport allUnused\n",
                     "module\nimportall Unused\n", "import «Unused»\n", "import«Unused»\n",
                     "import /- -/ Unused\n", "import/- -/Unused\n", "import--\nUnused\n",
                     "import Unused.1\n", "import Unused..X\n", "import Unused.'a\n",
                     "import Unusedλ\n", "import Unused.«A»\n", "prelude import Unused\n"]:
            self.refused_at_the_top(spec, code, "is locked, but it imports")
        # Lean prints a name that ends in _hyg or _inaccessible without its quotes.
        for name in ["Unused™", "«Unused.A»", "«../Unused»", "Unused'", "Unused.«..».A._hyg",
                     "Unused.«».A._hyg", "«../Unused»._hyg", "Unused.«..».A._inaccessible"]:
            self.refused_at_the_top(spec, f"import {name}\n", "in the name of the import")

    def test_what_check_sh_trusts_is_locked(self) -> None:
        # check.sh builds a locked file outside the sandbox. So it must take no other file for a locked one.
        paths = [f"{PACKAGE}/RulesAeneas/NewSpec.lean", f"{PACKAGE}/RulesAeneas/Deep/NewSpec.lean",
                 "lean/wire-codec/WireSpec.lean", "lean/wire-codec/WireCodec/Deep/NewSpec.lean"]
        for path in paths:
            self.write(path, "#eval 1\n")
        spec = f"{PACKAGE}/RulesAeneas/RustSpec.lean"
        self.write(spec, "import WireSpec\nimport WireCodec.Deep.NewSpec\nimport RulesAeneas.Deep.NewSpec\n"
                   + (self.repo / spec).read_text(encoding="utf-8"))
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout)
        # The other files that decide what is proved, and how. The README says that they are locked.
        paths += [f"{PACKAGE}/{file.name}" for file in (self.repo / PACKAGE).iterdir()
                  if file.is_file() and file.name not in (".gitignore", "README.md", "RulesAeneas.lean")]
        for path in [*paths, spec]:
            with self.subTest(path=path):
                self.assertTrue(matches(path, G1_GLOBS), "not G1-locked")

    def test_a_locked_file_imports_only_locked_files(self) -> None:
        spec = f"{PACKAGE}/RulesAeneas/RustSpec.lean"
        self.refused_at_the_top(spec, "import RulesAeneas.Bytes\n", "is locked, but it imports")
        self.refused_at_the_top("lean/wire-codec/WireCodec/CodecSpec.lean", "import WireCodec.CodecProofs\n",
                                "is locked, but it imports")


# What Aeneas would write for some Rust. ok~1 is ok in Generated.lean and ok1x in Renamed.lean.
CODE = """module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
namespace core_types
def emission~0.ok~1 (x~2 : Std.U64) : Result Std.U64 := Result.ok x~2
def emission~0.function (x~1 : Std.U64) : Result Std.U64 := ok x~1
def merkle~3.root~4 : Std.U64 := 1#u64
structure emission~0.Extra~5 where
  root~6 : Std.U64
def emission~0.field (merkle~7 : emission~0.Extra~5) : Std.U64 := merkle~3.root~4
def emission~0.right_field (merkle~7 : emission~0.Extra~5) : Std.U64 := merkle~7.root~6
def emission~0.P~8 : emission~0.Extra~5 := { root~6 := 1#u64 }
def emission~0.P~9.root~10 : Std.U64 := 0#u64
def emission~0.constant : Std.U64 := emission~0.P~8.root~6
def merkle~3.level~11 : Std.U64 := 2#u64
def emission~0.merkle~12.level~13 : Std.U64 := 3#u64
def emission~0.module : Std.U64 := merkle~3.level~11
inductive emission~0.Pick~14 where
| a~15 : emission~0.Pick~14
| b~16 : emission~0.Pick~14
def emission~0.Pick~14.pattern (r~17 : core.result.Result emission~0.Pick~14 Std.U8) : emission~0.Pick~14 :=
  match r~17 with
  | core.result.Result.Ok a~18 => a~18
  | _ => emission~0.Pick~14.b~16
def emission~0.right_pattern (r~17 : core.result.Result Std.U64 Std.U8) : Std.U64 := match r~17 with
  | core.result.Result.Ok a~18 => a~18
  | _ => 0#u64
def _root_~19.limit~20 : Std.U64 := 0#u64
"""
MISREAD = """Lean misreads core_types.emission.function: it takes Aeneas.Std.Result.ok for core_types.emission.ok
Lean misreads core_types.emission.field: it takes core_types.merkle.root for core_types.emission.Extra.root
Lean misreads core_types.emission.constant: it takes core_types.emission0x.Extra5x.root6x for core_types.emission.P.root
Lean misreads core_types.emission.module: it takes core_types.merkle.level for core_types.emission.merkle.level
Lean misreads core_types.emission.Pick.pattern: it takes core_types.emission.Pick for Unit
Lean misreads core_types.emission.Pick.pattern.match_1: it takes core_types.emission.Pick for Unit
core_types._root_.limit is not in Generated.lean under that name, or core_types._root_19x.limit20x is not in Renamed.lean
"""


@unittest.skipUnless((REPO_ROOT / PACKAGE / ".lake/sandbox").exists() and REAL_LEAN,
                     "needs the proofs, built by check.sh")
class Audit(unittest.TestCase):
    """check.sh passes on the real package, so here Axioms.lean reads one that has only the mistakes."""

    def test_lean_must_read_the_names_as_aeneas_means_them(self) -> None:
        output = self.audit({"Generated": re.sub(r"~\d+", "", CODE)}, renamed=re.sub(r"~(\d+)", r"\1x", CODE))
        found = re.findall(r"^error: (Lean misreads .*|.* is not in .*\.lean)$", output, re.M)
        self.assertEqual(sorted(found), sorted(MISREAD.splitlines()))

    def test_every_kind_of_difference_is_found(self) -> None:
        # Each pair differs in one thing. A wrong field or variant is reported under its type, S or E.
        pairs = {
            "literal : Nat :=": ("1", "2"),
            "argument (x y : Nat) : Nat :=": ("x", "y"),
            "order (x y : Nat) : Nat :=": ("Nat.sub x y", "Nat.sub y x"),
            "library (x : Nat) : Nat :=": ("Nat.succ x", "Nat.pred x"),
            "level : Nat :=": ("(ULift.up.{0} 1).down", "(ULift.up.{1} 1).down"),
            "binder : Nat → Nat → Nat := fun": ("(_ : Nat) => id", "(_ : id Nat) => id"),
            "value : Nat :=": ("let x := 1; x", "let x := 2; x"),
            "type :": ("Nat := (1 : Nat)", "id Nat := (1 : Nat)"),
            "_field (s : S) : Nat :=": ("s.a", "s.b"),
            "_variant : E :=": ("E.a", "E.b"),
        }
        types = "structure S where\n  a : Nat\n  b : Nat\ninductive E where\n| a\n| b\ninductive variants where\n| a\n"
        ours, theirs = ("module\n@[expose] public section\nnamespace core_types\n" + types + "| b\n" * side +
                        "".join(f"def {head} {body[side]}\n" for head, body in pairs.items()) for side in (0, 1))
        found = re.findall(r"^error: Lean misreads core_types\.(\w+)", self.audit({"Generated": ours}, renamed=theirs), re.M)
        self.assertEqual({head.split()[0] for head in pairs if head[0] != "_"} | {"S", "E", "variants"}, set(found))

    def test_the_rust_may_use_only_models_in_the_list(self) -> None:
        found = self.audit({"Generated": "import Aeneas\nopen Aeneas Aeneas.Std\n"
                            "def core_types._x (n : I64) (v : alloc.vec.Vec U64) := (v.len, (n % n : Result I64))\n"})
        self.assertEqual(re.findall(r"error: (.*) is not in the list of models", found),
                         ["Aeneas.Std.instHModIScalarResult"])

    def test_a_statement_is_about_the_function_that_users_call(self) -> None:
        # The path of the second one is wrong. Charon did not find the third one, but it is translated.
        started = ("core_types.emission.scheduled_supply_after core_types::emission::scheduled_supply_after\n"
                   "core_types.asert.expand core_types::asert::expand::{core_types::other::asert}::expand\n")
        found = self.audit({"Generated": "def core_types.asert.compress : Nat := 0\n"}, started)
        self.assertNotIn("error: core_types.emission.scheduled_supply_after is not the function that", found)
        self.assertIn("error: core_types.asert.expand is not the function that users call as", found)
        self.assertIn("error: core_types.asert.compress is not the function that users call as", found)

    @unittest.skipUnless(REAL_BWRAP and shutil.which("charon") and shutil.which("aeneas"), "needs all the tools")
    def test_a_theorem_without_a_proof_is_refused(self) -> None:
        """This runs all of check.sh, on a copy of the built package. No tool here is a stand-in."""
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp).resolve() / "repo"
            shutil.copytree(REPO_ROOT, repo, symlinks=True,
                            ignore=lambda folder, _: [".git", "target", "packages", "aegis"])
            package = repo / PACKAGE
            (package / ".lake/packages").symlink_to((REPO_ROOT / PACKAGE / ".lake/packages").resolve())
            file = package / "RulesAeneas/Refutations.lean"
            text, proof = file.read_text(encoding="utf-8"), ":= ⟨_, must_accept header⟩\n"
            self.assertEqual(text.count(proof), 1)
            file.write_text(text.replace(proof, ":= sorry\n"), encoding="utf-8")
            result = subprocess.run(["bash", str(package / "check.sh")], text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("=== Checking the proofs ===", result.stdout)
            self.assertIn("sorryAx", result.stdout.split("=== Checking the proofs ===")[1])

    def audit(self, modules: dict[str, str], started: str = "", renamed: str = "") -> str:
        modules = {"Generated": ""} | modules
        files = {f"RulesAeneas/{name}": text for name, text in modules.items()}
        files["RulesAeneas/RustSpec"] = "".join(f"import RulesAeneas.{name}\n" for name in modules)
        files |= {"renamed/Renamed": renamed}
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in files.items():
                file = Path(tmp) / f"{name}.lean"
                file.parent.mkdir(exist_ok=True)
                file.write_text(text, encoding="utf-8")
                top = str(file.parent) if name == "renamed/Renamed" else tmp
                self.lake_env(tmp, "lean", "-R", top, "-o", str(file.with_suffix(".olean")), str(file))
            for folder, text in {"release/out": modules["Generated"], "renamed": renamed}.items():
                names = re.findall(r"^(?:def|structure|inductive) (\S+)", text, re.M)
                items = [{"def_id": i, "lean_name": f"core_types.{name}"} for i, name in enumerate(names)]
                lists = dict.fromkeys(["types", "globals", "trait_decls", "trait_impls"], []) | {"functions": items}
                (Path(tmp) / folder).mkdir(parents=True, exist_ok=True)
                (Path(tmp) / folder / "translation.json").write_text(json.dumps(lists), encoding="utf-8")
            (Path(tmp) / "started").write_text(started, encoding="utf-8")
            return self.lake_env(tmp, "lean", "--run", "Axioms.lean", tmp, status=1)

    def lake_env(self, first: str, *command: str, status: int = 0) -> str:
        script = f'LEAN_PATH="{first}:$LEAN_PATH" exec "$@"'
        result = subprocess.run(["lake", "env", "bash", "-c", script, "bash", *command], text=True,
                                cwd=REPO_ROOT / PACKAGE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(result.returncode, status, result.stdout)
        return result.stdout


@unittest.skipUnless(shutil.which("charon") or os.environ.get("GITHUB_JOB") == "prove", "needs Charon")
class RuleFunctions(unittest.TestCase):
    """verification/rule-functions.txt has every function that the rules reach and that has no proof (#735).
    docs/rust-rule-coverage.md rests on it. test_rust_rule_coverage.py checks that page without these tools."""

    def test_the_list_is_what_charon_finds(self) -> None:
        self.assertEqual(rule_functions.problems(REPO_ROOT), [])

    def test_a_wrong_list_is_refused(self) -> None:
        tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tmp)
        for folder in (CRATE, PACKAGE):
            shutil.copytree(REPO_ROOT / folder, tmp / folder, ignore=shutil.ignore_patterns(".lake", "target"))
        # The workspace with one member, so that Cargo does not ask for the other crates.
        workspace = (REPO_ROOT / "Cargo.toml").read_text(encoding="utf-8")
        workspace = re.sub(r"(?s)\bmembers = \[.*?\]", f'members = ["{CRATE}"]', workspace)
        (tmp / "Cargo.toml").write_text(workspace, encoding="utf-8")
        (tmp / "Cargo.lock").write_text('version = 4\n\n[[package]]\nname = "core-types"\nversion = "0.1.0"\n',
                                        encoding="utf-8")
        # Keep one claim and make the list anew, so that this does not depend on what is proved.
        axioms = tmp / PACKAGE / "Axioms.lean"
        source = axioms.read_text(encoding="utf-8")
        claim = re.search(r"(?s)  ⟨`RulesAeneas\.block_id_matches,.*?⟩", source)[0]
        axioms.write_text(re.sub(r"(?s)(?<=List Claim := \[\n).*?(?=\]\n)", lambda _: claim, source, count=1),
                          encoding="utf-8")
        text = rule_functions.write(rule_functions.reached(tmp), {})
        # A new function in the rule code.
        rules = tmp / CRATE / "src/chain_rules.rs"
        source = rules.read_text(encoding="utf-8")
        call = "        parent: header.prev_hash,\n"
        self.assertEqual(source.count(call), 1)
        rules.write_text(source.replace(call, "        parent: planted(header.prev_hash),\n")
                         + "\nfn planted(id: Hash32) -> Hash32 {\n    id\n}\n", encoding="utf-8")
        # A proved function that the list still calls unproved, and one that it leaves out.
        listed = tmp / "verification/rule-functions.txt"
        [proved] = (line for line in text.splitlines() if line.startswith("proved"))
        _, methods, name = proved.split()
        [gone] = [line for line in text.splitlines() if line.endswith("::outworks")]
        listed.write_text(text.replace(proved, proved.replace("proved  ", "unproved", 1)).replace(gone + "\n", ""),
                          encoding="utf-8")
        self.assertEqual(rule_functions.problems(tmp), sorted([
            "core_types::chain_rules::outworks is a rule function that is not in rule-functions.txt",
            "core_types::chain_rules::planted is a rule function that is not in rule-functions.txt",
            f"{name} is proved and reached by {methods.replace(',', ', ')}, not as rule-functions.txt says"]))
        # Methods that the compiler normally writes. Without the refusal, they would be missing from the list.
        rules.write_text(source, encoding="utf-8")
        codec = tmp / CRATE / "src/codec.rs"
        source = codec.read_text(encoding="utf-8")
        eq = "impl PartialEq for OutPoint {\n    fn eq(&self, other: &Self) -> bool {\n        self.txid == other.txid\n    }\n}\n"
        struct = re.search(r"#\[derive\(([^)]*)\)\]\npub struct OutPoint \{", source)
        traits = ", ".join(t for t in struct[1].split(", ") if t != "PartialEq")
        by_hand = source.replace(struct[0], struct[0].replace(struct[1], traits)) + "\n"
        for planted, message in ((eq, "written by hand.*eq"), ("#[automatically_derived]\n" + eq, "automatically_derived")):
            with self.subTest(message=message):
                codec.write_text(by_hand + planted, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    rule_functions.problems(tmp)


if __name__ == "__main__":
    unittest.main()
