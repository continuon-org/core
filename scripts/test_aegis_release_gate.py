"""Tests for the Aegis release gate: each bad app or scan must be refused."""
import contextlib
import copy
import datetime
import hashlib
import io
import json
import re
import shutil
import struct
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent

sys.path.insert(0, str(HERE))
import aegis_apk_surface as surface  # noqa: E402
import aegis_release_gate as gate  # noqa: E402
import aegis_sbom as sbom  # noqa: E402

DAY = datetime.date(2026, 12, 24)
A = "http://schemas.android.com/apk/res/android:"
DUMP = f"""N: android=http://schemas.android.com/apk/res/android (line=2)
  E: manifest (line=2)
    A: package="org.example" (Raw: "org.example")
      E: uses-permission (line=6)
        A: {A}name(0x01010003)="android.permission.INTERNET" (Raw: "android.permission.INTERNET")
      E: application (line=16)
        A: {A}allowBackup(0x01010280)=false
          E: receiver (line=34)
            A: {A}name(0x01010003)="org.example.R" (Raw: "org.example.R")
      E: uses-feature (line=40)
"""


def dex(strings, types, classes=(), methods=()):
    """A minimal dex: string indices for types, type indices for classes
    (with the method indices each defines), (type, name) for methods."""
    head = 0x70
    string_ids, type_ids = head, head + 4 * len(strings)
    method_ids = type_ids + 4 * len(types)
    class_defs = method_ids + 8 * len(methods)
    data = class_defs + 32 * len(classes)
    body, offsets = b"", []
    for s in strings:
        offsets.append(data + len(body))
        body += bytes([len(s)]) + s.encode() + b"\0"
    defs = b""
    for t, own in classes:
        at = data + len(body)
        # No fields, no direct methods, then virtual ones: index step, flags, code.
        body += bytes([0, 0, 0, len(own)])
        last = 0
        for m in own:
            body += bytes([m - last, 1, 0])
            last = m
        defs += struct.pack("<8I", t, 0, 0, 0, 0, 0, at, 0)
    out = bytearray(b"dex\n039\0".ljust(head, b"\0"))
    struct.pack_into("<4I", out, 0x38, len(strings), string_ids, len(types), type_ids)
    struct.pack_into("<4I", out, 0x58, len(methods), method_ids, len(classes), class_defs)
    return bytes(out) + struct.pack(f"<{len(strings)}I", *offsets) + struct.pack(f"<{len(types)}I", *types) \
        + b"".join(struct.pack("<2HI", t, 0, n) for t, n in methods) + defs + body


def quietly(call, *args):
    """(exit code, what it printed)"""
    text = io.StringIO()
    with contextlib.redirect_stdout(text), contextlib.redirect_stderr(text):
        return call(list(args)), text.getvalue()


# As dexdump 35 prints it.
DUMPED = """Class #0            -
  Class descriptor  : 'Lkotlin/io/Net;'
  Superclass        : 'Ljava/lang/Object;'
  Interfaces        -
0005e0: 2200 0100                              |0000: new-instance v0, Ljava/net/URL; // type@0001
Class #1            -
  Class descriptor  : 'Lorg/continuon/aegis/Main;'
  Superclass        : 'Landroid/app/Activity;'
  Interfaces        -
    #0              : 'Landroid/view/View$OnClickListener;'
0005f0: 1a00 0000                              |0000: const-string v0, "x, Landroid/webkit/WebView; // type@0009" // string@0000
0005f4: 7110 0100 0000                         |0002: invoke-static {v0}, Ljava/lang/Class;.forName:(Ljava/lang/String;)Ljava/lang/Class; // method@0001
0005fa: 6200 0100                              |0005: sget-object v0, Landroid/os/Build;.MODEL:Ljava/lang/String; // field@0001
0005fe: 1f00 0200                              |0007: check-cast v0, [Landroid/net/Uri; // type@0002
000602: 7010 0300 0000                         |0009: invoke-direct {v0}, Lkotlin/io/Net;.<init>:()V // method@0003
000608: fc10 0000 0000                         |000c: invoke-custom {v0}, call_site@0000
020608: 2200 0900                              |10000: new-instance v0, Ljava/net/Socket; // type@0009
02060c: 7110 0a00 0000                         |10002: invoke-static {v0}, Ljava/util/ServiceLoader;.load:(Ljava/lang/Class;)Ljava/util/ServiceLoader; // method@000a
"""


class Surface(unittest.TestCase):
    def test_manifest_lines_keep_the_nesting_and_drop_line_numbers(self):
        self.assertEqual(surface.manifest_lines(DUMP), [
            'manifest package="org.example"',
            'manifest/uses-permission name="android.permission.INTERNET"',
            "manifest/application allowBackup=false",
            'manifest/application/receiver name="org.example.R"',
            "manifest/uses-feature",
        ])

    def test_a_text_cannot_hide_part_of_itself(self):
        line = lambda v: f"E: manifest (line=1)\n  A: {A}label(0x01010001)={v}"
        text = '"a" (Raw: "b")'
        self.assertEqual(surface.manifest_lines(line(f'"{text}" (Raw: "{text}")')), [f'manifest label="{text}"'])
        self.assertEqual(surface.manifest_lines(line('"a" (Raw: "a")')), ['manifest label="a"'])
        with self.assertRaises(surface.Bad):
            surface.manifest_lines(line('"a" (Raw: "b") (Raw: "c")'))

    def test_a_line_aapt2_never_printed_before_is_refused(self):
        for bad in ("        T: 'text'\n", "", "        A: strange\n"):
            with self.assertRaises(surface.Bad):
                surface.manifest_lines(DUMP + bad if bad else bad)

    def test_dex_names_outside_classes_and_inherited_calls(self):
        strings = ["Landroid/system/Os;", "Lorg/continuon/aegis/Main;", "[Landroid/webkit/WebView;", "I", "socket", "startActivity", "home"]
        used, defined, methods = surface.dex_types(dex(
            strings, [0, 1, 2, 3], classes=[(1, [2])], methods=[(0, 4), (1, 5), (1, 6)]))
        self.assertEqual(used - defined, {"android.system.Os", "android.webkit.WebView"})
        self.assertEqual(defined, {"org.continuon.aegis.Main"})
        # home() is the app's own; startActivity() only looks like it.
        self.assertEqual(methods, {"android.system.Os.socket", "inherited.startActivity"})

    def test_what_each_package_uses(self):
        named = surface.dex_uses(DUMPED, 2)
        self.assertEqual(surface.uses(named, {"kotlin.io.Net", "org.continuon.aegis.Main"}), [
            "uses kotlin.io java.net.URL",
            "uses org.continuon.aegis android.app.Activity",
            "uses org.continuon.aegis android.net.Uri",
            "uses org.continuon.aegis android.os.Build",
            "uses org.continuon.aegis android.view.View$OnClickListener",
            "uses org.continuon.aegis invoke-by-handle",
            "uses org.continuon.aegis java.lang.Class.forName",
            "uses org.continuon.aegis java.net.Socket",
            "uses org.continuon.aegis java.util.ServiceLoader",
        ])
        with self.assertRaises(surface.Bad):  # a header that is not one, or a format this does not know
            surface.dex_uses(DUMPED, 1)
        with self.assertRaises(surface.Bad):
            surface.dex_uses("", 1)

    def apk(self, folder, files, name="a.apk"):
        with zipfile.ZipFile(Path(folder) / name, "w") as z:
            for n, data in files:
                z.writestr(n, data)
        return Path(folder) / name

    def test_a_whole_apk(self):
        code = dex(["Lorg/continuon/aegis/Main;", "Landroid/net/Uri;", "La/B;", "Ljava/lang/Runtime;"], [0, 1, 2, 3],
                   classes=[(0, []), (2, [])], methods=[])
        dumped = "  Class descriptor  : 'Lorg/continuon/aegis/Main;'\n  Superclass        : 'Landroid/app/Activity;'\n  Class descriptor  : 'La/B;'\n"

        def run(tool, *args):
            return {"aapt2": DUMP, "dexdump": dumped, "readelf": " (NEEDED) x [libc.so]\n 1: 0 0 F G D UND write\n"}[Path(tool).name]
        files = [("AndroidManifest.xml", "x"), ("classes.dex", code), ("lib/x/l.so", b"\x7fELF")]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(surface, "run", run):
            lines = surface.surface(self.apk(tmp, files), "/sdk/aapt2")
            for want in ("file lib/x/l.so", "manifest manifest/application allowBackup=false", "class android.net.Uri", "class java.lang.Runtime",
                         "package a 1 classes", "package org.continuon.aegis",
                         "uses org.continuon.aegis android.app.Activity", "native lib/x/l.so library:libc.so", "native lib/x/l.so write"):
                self.assertIn(want, lines)
            # Code under another name counts too.
            hidden = surface.surface(self.apk(tmp, files + [("assets/more", dex(
                ["La/C;", "La/D;", "Landroid/webkit/WebView;"], [0, 1, 2], classes=[(0, []), (1, [])], methods=[]))]), "/sdk/aapt2")
            self.assertIn("class android.webkit.WebView", hidden)
            self.assertIn("package a 3 classes", hidden)
            # A second dex file is a line of its own: its calls into the first are not told apart.
            second = files + [("classes2.dex", dex(["Lorg/continuon/aegis/Two;"], [0], classes=[(0, [])], methods=[]))]
            with mock.patch.object(surface, "dex_uses", lambda *_: set()):
                two = surface.surface(self.apk(tmp, second), "/sdk/aapt2")
            self.assertEqual([x for x in two if x not in lines], ["file classes2.dex"])
            import warnings
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                twice = self.apk(tmp, files + [files[0]])
            for bad in (twice, self.apk(tmp, files[::2], "b.apk")):
                with self.assertRaises(surface.Bad):
                    surface.surface(bad, "/sdk/aapt2")

    def test_the_command_fails_on_a_difference(self):
        reviewed = [x for x in surface.REVIEWED.read_text().splitlines() if x and not x.startswith("#")]
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict("os.environ", AAPT2="aapt2"):
            apk, out = Path(tmp) / "a.apk", Path(tmp) / "r.json"
            apk.write_bytes(b"apk")
            for lines, code in ((reviewed, 0), (reviewed + ["class android.x.Y"], 1)):
                with mock.patch.object(surface, "surface", lambda *_: lines):
                    self.assertEqual(quietly(surface.main, str(apk), "--result", str(out))[0], code)
                    self.assertEqual(quietly(surface.main, str(apk))[0], code)
                r = json.loads(out.read_text())
                self.assertEqual((r["passed"], r["apk_sha256"]), (code == 0, hashlib.sha256(b"apk").hexdigest()))

    def test_native_imports(self):
        text = """     1: 0000000000000000     0 FUNC    GLOBAL DEFAULT  UND write@LIBC (2)
     2: 0000000000000000     0 FUNC    GLOBAL DEFAULT  UND connect
     3: 0000000000001000     8 FUNC    GLOBAL DEFAULT   12 Java_x
 0x0000000000000001 (NEEDED)             Shared library: [libc.so]
"""
        self.assertEqual(surface.native_imports(text), ["connect", "library:libc.so", "write"])
        with self.assertRaises(surface.Bad):
            surface.native_imports("")
        with self.assertRaises(surface.Bad):
            surface.native_imports(text + " 0x1d (RUNPATH)  Library runpath: [/data/local/tmp]\n")
        # As readelf prints a symbol with other flags, and the empty first entry.
        more = text + "     4: 0000000000000000     0 FUNC    GLOBAL DEFAULT  UND socket@LIBC (2)  [VARIANT_PCS]\n     0: 0000000000000000     0 NOTYPE  LOCAL  DEFAULT  UND \n"
        self.assertIn("socket", surface.native_imports(more))
        for line in (" 0x7fffffff (FILTER)  Filter library: [x.so]", " 0x7ffffffd (AUXILIARY)  Auxiliary library: [x.so]",
                     " 0x6ffffefc (AUDIT)  Audit library: [x.so]", "  5: 0  0 FUNC  GLOBAL DEFAULT  UND two names"):
            with self.assertRaises(surface.Bad, msg=line):
                surface.native_imports(f"{text}{line}\n")

    def test_every_kind_of_difference_is_refused(self):
        reviewed = ["file a", "class android.net.Uri", "class android.net.Uri"]
        self.assertEqual(surface.judge(list(reviewed), reviewed), [])
        for found in (reviewed[:2], reviewed + ["class android.x.Y"], ["file b", *reviewed[1:]], reviewed[::-1]):
            self.assertTrue(surface.judge(found, reviewed), found)

    def test_some_lines_are_refused_even_when_reviewed(self):
        for line in (
            'manifest manifest/uses-permission name="android.permission.READ_CONTACTS"',
            'manifest manifest/uses-permission-sdk-23 name="android.permission.RECORD_AUDIO"',
            'manifest manifest/application/service permission="android.permission.BIND_ACCESSIBILITY_SERVICE"',
            "manifest manifest/application debuggable=true",
            "manifest manifest/application label=\"Aegis\" allowBackup=true theme=@0x1",
            "class android.webkit.WebView", "class android.location.LocationManager", "class dalvik.system.DexClassLoader",
            "class java.lang.ProcessBuilder", "method android.system.Os.connect", "method inherited.startService", "method android.app.Activity.startService", "method android.content.Context.startService",
            "method android.app.PendingIntent.getService", "method android.app.PendingIntent.getForegroundService",
            "native lib/arm64-v8a/libaegis_jni.so connect", "native lib/arm64-v8a/libaegis_jni.so dlopen",
            *("uses org.continuon.aegis " + x for x in (
                "java.net.URL", "java.net.URLConnection", "java.net.HttpURLConnection", "javax.net.ssl.HttpsURLConnection", "java.net.DatagramSocket",
                "java.lang.Class.forName", "java.lang.Class.getMethod", "java.lang.Class.getDeclaredConstructors", "java.lang.Class.getClassLoader",
                "java.lang.reflect.Method", "java.lang.invoke.MethodHandles", "java.lang.ClassLoader.loadClass", "java.lang.Runtime",
                "java.lang.System.load", "java.util.ServiceLoader", "java.util.ResourceBundle", "android.webkit.WebView", "dalvik.system.InMemoryDexClassLoader", "invoke-by-handle")),
        ):
            self.assertEqual(surface.judge([line], [line]), [f"never allowed: {line}"])

    def test_the_reviewed_list_itself_has_none_of_them(self):
        lines = [x for x in surface.REVIEWED.read_text().splitlines() if not x.startswith("#")]
        self.assertEqual(surface.forbidden(lines), [])
        self.assertEqual(sorted(x for x in lines if "uses-permission" in x), [
            f'manifest manifest/uses-permission name="android.permission.{p}"'
            for p in ("CAMERA", "HIDE_OVERLAY_WINDOWS", "INTERNET", "POST_NOTIFICATIONS", "RECEIVE_BOOT_COMPLETED", "USE_BIOMETRIC")])
        # What the Kotlin library names, the app's own classes do not.
        self.assertIn("uses kotlin.io java.net.URL", lines)
        self.assertIn("uses org.continuon.aegis java.net.Socket", lines)
        for abi in ("arm64-v8a", "x86_64"):
            self.assertIn(f"file lib/{abi}/libaegis_jni.so", lines)


def package(name, version, eco="crates.io", *flaws):
    return {"package": {"name": name, "version": version, "ecosystem": eco},
            "vulnerabilities": [{"id": f, "summary": "bad"} for f in flaws]}


class Scanners(unittest.TestCase):
    CRATES, SHIPPED = {"k@1.0.0"}, {"g:zx:3"}

    def osv(self, *packages):
        return gate.osv({"results": [{"packages": list(packages)}]}, self.CRATES, self.SHIPPED)

    def test_osv_counts_only_flaws_in_the_app(self):
        zx, k = package("g:zx", "3", "Maven"), package("k", "1.0.0", "crates.io", "RUSTSEC-1")
        found, tools, notes, n = self.osv(zx, k, package("g:tool", "1", "Maven", "GHSA-1"), package("k", "2.0.0", "crates.io", "RUSTSEC-2"))
        self.assertEqual((found, n), ({"RUSTSEC-1 k@1.0.0": "k@1.0.0: bad"}, 4))
        # Another part of the repository does not build Aegis.
        self.assertEqual(tools, {"GHSA-1 g:tool:1": "bad"})
        self.assertIn("1 known flaws in build tools: g:tool:1", notes[0])
        self.assertIn("k@2.0.0", notes[1])
        self.assertEqual(list(self.osv(package("g:zx", "3", "Maven", "GHSA-9"), k)[0]), ["GHSA-9 g:zx:3", "RUSTSEC-1 k@1.0.0"])

    def test_osv_refuses_malware_in_a_build_tool_and_a_scan_that_missed_a_library(self):
        zx, k = package("g:zx", "3", "Maven"), package("k", "1.0.0")
        self.assertEqual(list(self.osv(zx, k, package("g:tool", "1", "Maven", "MAL-1"))[0]), ["MAL-1 g:tool:1"])
        alias = package("g:tool", "1", "Maven", "GHSA-2")
        alias["vulnerabilities"][0]["aliases"] = ["MAL-2"]
        self.assertEqual(list(self.osv(zx, k, alias)[0]), ["GHSA-2 g:tool:1"])
        for seen in ((zx,), (k,), (zx, package("k", "1.0.1"))):
            with self.assertRaises(gate.Bad):
                self.osv(*seen)

    def test_an_accepted_finding_expires(self):
        table = {"F": {"reason": "why", "until": "2026-12-25"}, "GONE": {"reason": "old"}}
        r = gate.result("osv", {"F": "x"}, table, DAY)
        self.assertTrue(r["passed"])
        self.assertIn("GONE", r["notes"][0])
        self.assertFalse(gate.result("osv", {"F": "x"}, table, DAY + datetime.timedelta(1))["passed"])
        self.assertFalse(gate.result("osv", {"F": "x", "G": "y"}, table, DAY)["passed"])

    def test_the_committed_table_is_well_formed(self):
        for tool in ("osv", "build_tools", "mobsf", "codeql"):
            gate.accepted(tool)

    def scan(self):
        return {"sha256": "aa", "manifest_analysis": {"manifest_findings": []}, "certificate_analysis": {"certificate_findings": []},
                "network_security": {"network_findings": []}, "code_analysis": {"findings": {}, "summary": {"high": 0, "info": 1}}, "android_api": {"api_tcp": {"files": {"org/continuon/aegis/A.java": "5"}, "metadata": {}}},
                "logs": [{"status": "Decompiling APK to Java with JADX", "exception": None}], "java_files": ["kotlin.K", "org.continuon.aegis.A"],
                "binary_analysis": [{"name": f"lib/{a}/l.so", "nx": {"severity": "info", "description": "d"}} for a in "xy"],
                "trackers": {"trackers": []}, "domains": {}, "firebase_urls": [], "secrets": [],
                "exported_count": {"exported_activities": 0, "exported_services": 0, "exported_receivers": 0, "exported_providers": 0}}

    def test_mobsf(self):
        libs = {"lib/x/l.so", "lib/y/l.so"}
        self.enterContext(mock.patch.object(gate, "mobsf", lambda *a, real=gate.mobsf: real(*a, {"org.continuon.aegis.A"})))
        self.assertEqual(gate.mobsf(self.scan(), "aa", libs), {})
        with self.assertRaises(gate.Bad):
            gate.mobsf(self.scan(), "bb", libs)
        for other in (set(), {"lib/x/l.so"}, libs | {"lib/z/l.so"}):
            with self.assertRaises(gate.Bad):
                gate.mobsf(self.scan(), "aa", other)
        with self.assertRaises(gate.Bad):
            gate.mobsf(self.scan() | {"binary_analysis": []}, "aa", set())
        # As MobSF reports a decompiler that was stopped after it had written some classes.
        stopped = {"status": "Decompiling with JADX timed out", "exception": "TimeoutExpired(...)"}
        for logs in ([], [*self.scan()["logs"], stopped]):
            with self.assertRaises(gate.Bad):
                gate.mobsf(self.scan() | {"logs": logs}, "aa", libs)
        with self.assertRaises(gate.Bad):
            gate.mobsf(self.scan() | {"android_api": {"api_get_system_service": {}}}, "aa", libs)
        for files in ({}, {"com/google/zxing/A.java": "5"}):
            with self.assertRaises(gate.Bad):
                gate.mobsf(self.scan() | {"android_api": {"api_tcp": {"files": files, "metadata": {}}}}, "aa", libs)
        # As MobSF reports it when its decompiler times out.
        for part in ("android_api", "code_analysis", "binary_analysis"):
            with self.assertRaises(gate.Bad):
                gate.mobsf(self.scan() | {part: {"findings": {}, "summary": {}} if part == "code_analysis" else {}}, "aa", libs)
        for change in (
            lambda s: s["manifest_analysis"]["manifest_findings"].append({"rule": "r", "severity": "high", "title": "t"}),
            lambda s: s["certificate_analysis"]["certificate_findings"].append(["warning", "text", "title"]),
            lambda s: s["network_security"]["network_findings"].append({"severity": "high", "description": "d", "scope": ["*"]}),
            lambda s: s["code_analysis"]["findings"].update(r={"metadata": {"severity": "warning", "description": "d"}, "files": {"f": "1"}}),
            lambda s: s["code_analysis"]["findings"].update(r={"metadata": {"severity": "high", "description": "d"}, "files": {}}),
            lambda s: s["binary_analysis"][0]["nx"].update(severity="high"),
            lambda s: s["trackers"]["trackers"].append({"name": "T"}),
            lambda s: s["domains"].update({"example.com": {}}),
            lambda s: s["firebase_urls"].append("https://x.firebaseio.com"),
            lambda s: s["exported_count"].update(exported_services=1),
        ):
            s = self.scan()
            change(s)
            self.assertEqual(len(gate.mobsf(s, "aa", libs)), 1)
        # Two that MobSF 4.7.1 only guessed from the native library: a table of digits, and names glued together.
        guesses = ["00010203040506070809101112131415161718192021", "IsAssignableFrom0123456789abcdef"]
        self.assertEqual(gate.mobsf(self.scan() | {"secrets": guesses}, "aa", libs), {})
        for secret in ("GitHub token: ghp_x", '"api_password" : "hunter2"'):  # MobSF's two ways to name one
            self.assertEqual(list(gate.mobsf(self.scan() | {"secrets": [secret, *guesses]}, "aa", libs)), [f"secret {secret}"])
        for change in ({"browsable_activities": {"X": {}}},):
            self.assertEqual(len(gate.mobsf(self.scan() | change, "aa", libs)), 1)
        # A severity that this does not know counts.
        for severity, count in (("critical", 1), ("medium", 1), ("info", 0), ("secure", 0)):
            s = self.scan()
            s["code_analysis"]["findings"].update(r={"metadata": {"severity": severity, "description": "d"}, "files": {"f": "1"}})
            self.assertEqual(len(gate.mobsf(s, "aa", libs)), count)
        # The name says which library, or which file and how many places, so an acceptance covers no other.
        s = self.scan()
        s["binary_analysis"][1]["nx"].update(severity="high")
        s["code_analysis"]["findings"].update(r={"metadata": {"severity": "high", "description": "d"}, "files": {"f": "1", "g": "2,9"}})
        s["manifest_analysis"]["manifest_findings"] += [{"rule": "m", "severity": "high", "title": t} for t in "tu"]
        self.assertEqual(set(gate.mobsf(s, "aa", libs)), {"binary nx lib/y/l.so", "code r f x1", "code r g x2", "manifest m x2"})

    def test_mobsf_must_have_decompiled_every_class_of_the_app(self):
        libs, a, b = {"lib/x/l.so", "lib/y/l.so"}, "org.continuon.aegis.A", "org.continuon.aegis.B"
        self.assertEqual(gate.mobsf(self.scan(), "aa", libs, {a}), {})
        # A decompiler that crashed after the first class: nothing in MobSF's log says so.
        for classes in ({a, b}, set()):
            with self.assertRaises(gate.Bad):
                gate.mobsf(self.scan(), "aa", libs, classes)

    def sarif(self, *uris, read=(), **kinds):
        def at(uris):
            return [{"physicalLocation": {"artifactLocation": {"uri": u}, "region": {"startLine": 3}}} for u in uris]
        notes = [{"descriptor": {"id": f"rust/diagnostics/{k.replace('_', '-')}"}, "locations": at([u])}
                 for k, us in ({"successfully_extracted_files": read} | kinds).items() for u in us]
        return {"runs": [{"invocations": [{"toolExecutionNotifications": notes}],
                          "results": [{"ruleId": "r", "message": {"text": "m"}, "locations": at([u])} for u in uris]}]}

    def test_every_file_that_cargo_read_is_the_apps(self):
        top = f"{gate.ROOT}/crates/aegis-jni"
        ours = {f"crates/aegis-jni/src/{n}" for n in ("lib.rs", "a b.rs")} | {"aegis/android/app/src/main/java/A.java"}
        self.enterContext(mock.patch.object(gate, "app_sources", lambda: ours))
        self.assertEqual(gate.compiled_elsewhere(f"/t/libaegis_jni.so: {top}/src/lib.rs {top}/src/a\\ b.rs\n"), [])
        for other in ("aegis/android/app/src/main/java/A.java", "crates/aegis-jni/src/gone.rs", "docs/x.rs", "docs/x.s", "crates/aegis-jni/src/x.inc", "crates/aegis-jni/tests/x.rs", "../x.rs"):
            self.assertEqual(len(gate.compiled_elsewhere(f"/t/x.so: {top}/src/lib.rs {top}/src/../../../{other}\n")), 1, other)
        with self.assertRaises(gate.Bad):
            gate.compiled_elsewhere("/t/x.so: \n")

    def test_codeql_needs_both_languages_and_reads_only_the_app(self):
        sarif, app = self.sarif, "crates/aegis-check/src/tx.rs"
        self.enterContext(mock.patch.object(gate, "source_line", lambda uri, line: "let x;"))
        found, notes = gate.codeql({"java-kotlin/java.sarif": sarif(), "rust/rust.sarif": sarif(
            app, "crates/node/src/x.rs", "crates/aegis-check/tests/t.rs")}, set())
        self.assertEqual(list(found), [f"r {app} x1: let x;"])
        # A second finding of the same kind in the same file is not covered by an acceptance of the first.
        twice, _ = gate.codeql({"java": sarif(), "rust": sarif(app, app)}, set())
        self.assertEqual(list(twice), [f"r {app} x2: let x;"])
        self.assertIn("2 result(s)", notes[0])
        nowhere = sarif(app)
        del nowhere["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]
        self.assertEqual(list(gate.codeql({"java": sarif(), "rust": nowhere}, set())[0]), [f"r {app} x1: (no line)"])
        for one in ("rust", "java"):
            with self.assertRaises(gate.Bad):
                gate.codeql({one: sarif()}, set())
        # An accepted finding does not cover the same kind of finding at another line of the file.
        with mock.patch.object(gate, "source_line", lambda uri, line: "let y;"):
            self.assertEqual(list(gate.codeql({"java": sarif(), "rust": sarif(app)}, set())[0]), [f"r {app} x1: let y;"])

    def test_which_code_is_the_app(self):
        self.assertEqual(gate.own_crates(), {f"crates/aegis-{c}" for c in ("check", "chain", "jni", "qr", "report", "trezor")})
        java = "java/org/continuon/aegis/Evil.kt"
        for path, inside in (("crates/aegis-jni/src/lib.rs", True), ("crates/aegis-jni/build.rs", True), ("crates/aegis-jni/impl/x.rs", True), ("crates/aegis-jni/tests/x.rs", False),
                             ("crates/aegis-cli/src/main.rs", False), (f"aegis/android/app/src/main/{java}", True),
                             (f"aegis/android/app/src/release/{java}", True), (f"aegis/android/app/src/debug/{java}", False)):
            self.assertEqual(gate.in_app(path), inside, path)

    def test_the_build_itself_refuses_what_cargo_does_not_list(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "x.d").write_text(f"/t/x.so: {gate.ROOT}/crates/aegis-jni/src/lib.rs\n")
            self.assertEqual(quietly(gate.main, "sources", f"{tmp}/x.d")[0], 0)
            with mock.patch.object(gate, "app_sources", side_effect=gate.Bad("assembly")):
                self.assertEqual(quietly(gate.main, "sources", f"{tmp}/x.d")[0], 1)

    def test_what_cargo_does_not_list_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "crates/a/src").mkdir(parents=True)
            code = root / "crates/a/src/lib.rs"
            self.enterContext(mock.patch.multiple(gate, ROOT=root, own_crates=lambda: {"crates/a"}, app_code=lambda: re.compile("crates/a/.*")))
            code.write_text("fn a(link: &str) {} // WASM, asm_x, a link")
            self.assertEqual(gate.app_sources(), {"crates/a/src/lib.rs"})
            for text in ('core::arch::global_asm!(".include \\"docs/x.s\\"");', 'use core::arch::global_asm as g; g!(".incbin \\"docs/x\\"");',
                         "std::arch::asm!()", "core::arch::naked_asm!()", '#[link(name = "../docs/x.a", kind = "static", modifiers = "+verbatim")]'):
                code.write_text(text)
                with self.assertRaises(gate.Bad, msg=text):
                    gate.app_sources()

    def test_a_new_crate_of_the_app_is_found(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "Cargo.toml").write_text("")
            (root.parent / f"{root.name}-out").mkdir()
            self.addCleanup(shutil.rmtree, root.parent / f"{root.name}-out")
            (root.parent / f"{root.name}-out/Cargo.toml").write_text("")
            for name, text in (("a", '[dependencies]\nb = {path = "../b"}\nx = "1"\n[dev-dependencies]\nno = {path = "../no"}'),
                               ("b", '[target."cfg(unix)".dependencies]\nc = {path = "../c"}\n[build-dependencies]\nd = {path = "../d"}'),
                               ("c", '[lib]\npath = "src/c.rs"'), ("d", ""), ("no", ""), ("w", "[dependencies]\nx.workspace = true"),
                               ("o", f'[dependencies]\nx = {{path = "../../{root.name}-out"}}'), ("g", '[dependencies]\nx = {path = "../gone"}'),
                               ("l", '[lib]\npath = "impl/lib.rs"'), ("m", '[lib]\npath = "src/../impl/lib.rs"'), ("s", '[package]\nbuild = "codegen.rs"'),
                               ("u", '[build_dependencies]\nb = {path = "../b"}'), ("i", '[lib]\npath = "src/implementation.in"'),
                               ("p", "[lib]\nproc-macro = true"), ("q", "[lib]\nproc_macro = true"), ("r", ""),
                               ("v", '[lib]\ncrate-type = ["proc-macro"]'), ("x", '[lib]\ncrate_type = ["proc-macro"]'),
                               ("y", '[project]\nbuild = "src/codegen.rs"')):
                (root / name).mkdir()
                if name in "rs":  # links an object file, which cargo does not list
                    (root / name / "build.rs").write_text('fn main() { println!("cargo:rustc-link-arg=docs/x.o"); }')
                (root / name / "Cargo.toml").write_text(text)
            with mock.patch.object(gate, "ROOT", root):
                self.assertEqual(gate.own_crates("a"), {"a", "b", "c", "d"})
                for bad in "wlmsoguipqrvxy":
                    with self.assertRaises(gate.Bad, msg=bad):
                        gate.own_crates(bad)
                for table in ("patch.crates-io", "replace"):
                    (root / "Cargo.toml").write_text(f'[{table}]\nk = {{path = "k"}}')
                    with self.assertRaises(gate.Bad):
                        gate.own_crates("a")

    def test_each_accepted_codeql_line_is_in_its_file(self):
        for key in gate.accepted("codeql"):
            name, code = key.split(": ", 1)
            uri = name.split(" ")[1]
            count = len((gate.ROOT / uri).read_text().splitlines())
            self.assertEqual([gate.source_line(uri, n) for n in range(1, count + 1)].count(code), 1, key)

    def test_the_line_says_which_one_it_is(self):
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gate, "ROOT", Path(tmp)):
            (Path(tmp) / "f").write_text("a;\nb  c;\n  a;\n")
            self.assertEqual([gate.source_line("f", n) for n in (1, 2, 3)], ["a; (1 of 2)", "b c;", "a; (2 of 2)"])
            for uri, n in (("f", 0), ("f", -1), ("f", 4), ("g", 1)):
                with self.assertRaises(gate.Bad):
                    gate.source_line(uri, n)

    def test_codeql_must_have_read_every_file_of_the_app(self):
        app, java = "crates/aegis-check/src/tx.rs", {"java": self.sarif()}
        gate.codeql(java | {"rust": self.sarif(read=[app], extraction_warnings=["crates/node/src/x.rs"])}, {app})
        for rust in (self.sarif(), self.sarif(read=[app], extraction_warnings=[app]), self.sarif(read=[app], extraction_errors=[app])):
            with self.assertRaises(gate.Bad):
                gate.codeql(java | {"rust": rust}, {app})
        # The same file under another spelling, and an error about no file in particular.
        found, _ = gate.codeql(java | {"rust": self.sarif(f"./{app}", read=[f"crates/x/../aegis-check/src/tx.rs"])}, {app})
        self.assertEqual([k.split(" x1")[0] for k in found], [f"r {app}"])
        with self.assertRaises(gate.Bad):
            gate.codeql(java | {"rust": self.sarif(read=[app], extraction_warnings=[f"./{app}"])}, {app})
        lost = self.sarif(read=[app], extraction_errors=[app])
        lost["runs"][0]["invocations"][0]["toolExecutionNotifications"][1]["locations"] = []
        with self.assertRaisesRegex(gate.Bad, "does not say which"):
            gate.codeql(java | {"rust": lost}, {app})
        sources = gate.app_sources()
        for path in ("crates/aegis-jni/src/lib.rs", "aegis/android/app/src/main/java/org/continuon/aegis/Vault.kt"):
            self.assertIn(path, sources)
        self.assertFalse([x for x in sources if "/tests/" in x or "node" in x])
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(gate, "ROOT", Path(tmp)):
            # A crate of the app may live outside crates/.
            with mock.patch.object(gate, "own_crates", lambda: {"aegis/x"}), mock.patch.object(gate, "app_code", lambda: re.compile("aegis/x/.*")):
                f = Path(tmp) / "aegis/x/src/lib.rs"
                f.parent.mkdir(parents=True)
                f.write_text('mod path;\nconst X: &str = include_str!("x");\n')
                self.assertEqual(gate.app_sources(), {"aegis/x/src/lib.rs"})
                (Path(tmp) / "hidden").mkdir()
                (f.parent / "sub").symlink_to(Path(tmp) / "hidden")
                with self.assertRaisesRegex(gate.Bad, "is a link"):
                    gate.app_sources()

    def test_osv_needs_both_databases(self):
        with tempfile.TemporaryDirectory() as tmp:
            zips = [Path(tmp) / "osv-scalibr" / n / "all.zip" for n in ("crates.io", "Maven")]
            for z in zips:
                z.parent.mkdir(parents=True)
                with zipfile.ZipFile(z, "w") as f:
                    for i in range(500):
                        f.writestr(f"GHSA-{i}.json", "{}")
            gate.databases(Path(tmp))
            good = zips[0].read_bytes()
            for z in zips:
                few = io.BytesIO()
                with zipfile.ZipFile(few, "w") as f:
                    for i in range(900):
                        f.writestr(f"GHSA-{i}" + (".json" if i < 499 else ""), "{}")
                for bad in (None, b"", good[:20], b"PK\5\6" + bytes(18), few.getvalue()):  # the fourth is a zip with nothing in it
                    z.unlink()
                    if bad is not None:
                        z.write_bytes(bad)
                    with self.assertRaises(gate.Bad):
                        gate.databases(Path(tmp))
                    z.write_bytes(good)

    def test_the_command_fails_on_an_open_finding_or_a_missing_database(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            table = t / "accepted.json"
            table.write_text(json.dumps({"osv": {}, "build_tools": {"GHSA-1 g:t:1": {"reason": "why"}}}))
            for n in ("crates.io", "Maven"):
                (t / "db/osv-scalibr" / n).mkdir(parents=True)
                with zipfile.ZipFile(t / "db/osv-scalibr" / n / "all.zip", "w") as f:
                    f.writestr("x", "")
            (t / "crates").write_text("k@1.0.0\n")
            (t / "shipped").write_text("")
            k = sbom.component("library", "k", "1.0.0", "excluded", "pkg:cargo/k@1.0.0")
            (t / "sbom").write_text(json.dumps({"components": [k, sbom.component("application", "jdk", "17", "excluded")]}))
            args = ["osv", *(str(t / x) for x in ("scan", "db", "crates", "shipped", "sbom", "out/r.json"))]
            with mock.patch.object(gate, "ACCEPTED", table), mock.patch.object(gate, "FEWEST_FLAWS", 0):
                for flaws, code in (((), 0), (("RUSTSEC-1",), 1)):
                    (t / "scan").write_text(json.dumps({"results": [{"packages": [package("k", "1.0.0", "crates.io", *flaws), package("g:t", "1", "Maven", "GHSA-1", "GHSA-2")]}]}))
                    self.assertEqual(quietly(gate.main, *args)[0], code)
                    r = json.loads((t / "out/r.json").read_text())
                    self.assertEqual((r["passed"], r["scanned"]), (code == 0, datetime.datetime.now(datetime.timezone.utc).date().isoformat()))
                    # A flaw in a build tool never fails the check, decided or not.
                    self.assertEqual({k: list(v) for k, v in r["build_tools"].items()}, {"open": ["GHSA-2 g:t:1"], "accepted": ["GHSA-1 g:t:1"]})
                table.write_text(json.dumps({"osv": {}, "build_tools": {"GHSA-1 g:t:1": {"reason": "why", "until": "2026-01-01"}}}))
                (t / "scan").write_text(json.dumps({"results": [{"packages": [package("k", "1.0.0", "crates.io"), package("g:t", "1", "Maven", "GHSA-1")]}]}))
                self.assertEqual(quietly(gate.main, *args)[0], 0)
                self.assertEqual(list(json.loads((t / "out/r.json").read_text())["build_tools"]["open"]), ["GHSA-1 g:t:1"])  # decided until then
                good = (t / "sbom").read_text()
                for other in ([], [k, sbom.component("library", "n", "1", "required", "pkg:maven/g/n@1", group="g")], [k, k | {"name": "l"}]):
                    (t / "sbom").write_text(json.dumps({"components": other}))
                    self.assertEqual(quietly(gate.main, *args)[0], 1)
                (t / "sbom").write_text(good)
                (t / "out/r.json").unlink()
                (t / "db/osv-scalibr/Maven/all.zip").unlink()
                self.assertEqual(quietly(gate.main, *args)[0], 1)
                self.assertFalse((t / "out/r.json").exists())


    def test_the_command_checks_the_libraries_and_the_app_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            table, scan = t / "accepted.json", self.scan()
            table.write_text(json.dumps({"mobsf": {}, "codeql": {}}))
            with zipfile.ZipFile(t / "a.apk", "w") as f:
                for n in ("lib/x/l.so", "lib/y/l.so"):
                    f.writestr(n, "x")
                names = ["Lorg/continuon/aegis/A$B;", "Lorg/continuon/aegis/A;", "Lkotlin/K;"]
                f.writestr("classes.dex", dex(names, [0, 1, 2], [(0, []), (1, []), (2, [])]))
            scan["sha256"] = hashlib.sha256((t / "a.apk").read_bytes()).hexdigest()
            for n in ("java", "rust"):
                (t / "sarif" / n).mkdir(parents=True)
            (t / "sarif/java/j.sarif").write_text(json.dumps(self.sarif()))
            with mock.patch.object(gate, "ACCEPTED", table):
                for change, code in (({}, 0), ({"binary_analysis": scan["binary_analysis"][:1]}, 1), ({"java_files": ["kotlin.K"]}, 1)):
                    (t / "scan").write_text(json.dumps(scan | change))
                    self.assertEqual(quietly(gate.main, "mobsf", str(t / "scan"), str(t / "a.apk"), str(t / "r.json"))[0], code)
                (t / "scan").write_text(json.dumps(scan | {"secrets": ["0a" * 50, "Digits12"]}))
                self.assertEqual(quietly(gate.main, "mobsf", str(t / "scan"), str(t / "a.apk"), str(t / "r.json"))[0], 0)
                self.assertRegex(json.loads((t / "r.json").read_text())["notes"][0], f"found 2 texts .*: {'0a' * 35}, Digits12$")
                for read, code in ((sorted(gate.app_sources()), 0), ((), 1)):
                    (t / "sarif/rust/r.sarif").write_text(json.dumps(self.sarif(read=read)))
                    self.assertEqual(quietly(gate.main, "codeql", str(t / "sarif"), str(t / "r.json"))[0], code)


class Report(unittest.TestCase):
    APK, UNSIGNED, COMMIT = "a" * 64, "b" * 64, "c" * 40

    def results(self):
        out = {n: {"check": n, "passed": True, "open": {}, "accepted": {}, "notes": []} | ({"apk_sha256": self.APK} if about else {})
               for n, (_, about) in gate.CHECKS.items()}
        out["build"] |= {"unsigned_sha256": self.UNSIGNED, "certificate_sha256": "d" * 64}
        out["osv"]["scanned"] = datetime.datetime.now(datetime.timezone.utc).date().isoformat()
        return out

    def make(self, results, record=None, ref="refs/heads/main"):
        return gate.report(results, self.APK, self.UNSIGNED, self.COMMIT, ref, "now", record)

    def test_a_pass_from_an_earlier_attempt_does_not_count(self):
        today = datetime.datetime.now(datetime.timezone.utc).date()
        jobs = {n: {"result": "success", "outputs": {}} for n in ("inputs", "build", "candidate", "network", "mobsf", "osv", "codeql")}
        self.assertEqual(gate.of_this_attempt(self.results(), jobs, today), self.results())
        for days, problems in ((0, []), (1, []), (2, ["osv"]), (29, ["osv"])):  # no job was repeated but the report
            data, _ = self.make(gate.of_this_attempt(self.results(), jobs, today + datetime.timedelta(days)))
            self.assertEqual([p.split(":")[0] for p in data["problems"]], problems, days)
        for job, checks in (("candidate", ["build", "surface"]), ("network", ["network"]), ("mobsf", ["mobsf"]), ("osv", ["osv"]), ("codeql", ["codeql"])):
            for state in ("failure", "skipped", "cancelled", None):
                now = {k: v for k, v in jobs.items() if k != job} | ({job: {"result": state}} if state else {})
                data, _ = self.make(gate.of_this_attempt(self.results(), now, today))
                self.assertEqual([p.split(":")[0] for p in data["problems"]], checks)
        found = self.results()["osv"] | {"passed": False, "open": {"F": "x"}}
        self.assertEqual(gate.of_this_attempt({"osv": found}, jobs | {"osv": {"result": "failure"}}, today), {"osv": found})

    def test_all_good_still_waits_for_the_review_of_this_build(self):
        record = {"unsigned_sha256": self.UNSIGNED, "open_serious": 0, "date": "d", "reviewer": "r", "url": "u"}
        data, md = self.make(self.results(), record)
        self.assertTrue(data["passed"] and "**Ready to install for testing.**" in md and self.APK in md)
        for other in (None, record | {"unsigned_sha256": "e" * 64}, record | {"open_serious": 1}):
            data, md = self.make(self.results(), other)
            self.assertTrue(data["passed"])
            self.assertNotIn("Ready to install", md)
            self.assertIn("Do not install yet", md)
        for unclear in (None, False, "", [], "0", -1):
            with self.assertRaises(gate.Bad):
                self.make(self.results(), record | {"open_serious": unclear})

    def test_only_main_can_say_ready(self):
        record = {"unsigned_sha256": self.UNSIGNED, "open_serious": 0, "date": "d", "reviewer": "r", "url": "u"}
        for ref in ("refs/pull/7/merge", "refs/heads/x", "refs/tags/v1", "refs/heads/main2", ""):
            data, md = self.make(self.results(), record, ref)
            self.assertTrue(data["passed"] and not data["ready"])
            self.assertNotIn("Ready to install", md)
            self.assertIn("not merged", md)
            self.assertIn(f"`{ref}`, not of `main`", md)

    def test_the_command_reads_the_file_and_fails_with_the_checks(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            (t / "a.apk").write_bytes(b"apk")
            digest = hashlib.sha256(b"apk").hexdigest()
            (t / "review.json").write_text(json.dumps(
                {"unsigned_sha256": self.UNSIGNED, "open_serious": 0, "date": "d", "reviewer": "r", "url": "u"}))
            (t / "results").mkdir()
            good = {n: {"result": "success"} for n in ("candidate", "network", "mobsf", "osv", "codeql")}
            (t / "jobs.json").write_text(json.dumps(good))

            def run(change=lambda r: None):
                results = self.results()
                for r in results.values():
                    r |= {"apk_sha256": digest} if "apk_sha256" in r else {}
                change(results)
                for n, r in results.items():
                    (t / "results" / f"{n}.json").write_text(json.dumps(r))
                with mock.patch.object(gate, "REVIEW", t / "review.json"):
                    code, _ = quietly(gate.main, "report", str(t / "results"), str(t / "jobs.json"), str(t / "a.apk"), self.UNSIGNED, self.COMMIT, "refs/heads/main", str(t / "out"))
                return code, json.loads((t / "out/report.json").read_text()), (t / "out/report.md").read_text()
            code, data, md = run()
            self.assertEqual((code, data["ready"], data["apk_sha256"]), (0, True, digest))
            self.assertIn("**Ready to install for testing.**", md)
            for change in (lambda r: r["osv"].update(passed=False), lambda r: [x.update(apk_sha256="f" * 64) for x in r.values()]):
                code, data, md = run(change)
                self.assertEqual((code, data["ready"]), (1, False))
                self.assertNotIn("Ready to install", md)
            (t / "jobs.json").write_text(json.dumps(good | {"osv": {"result": "cancelled"}}))
            self.assertEqual(run()[0], 1)

    def test_one_missing_failed_or_foreign_result_fails_it(self):
        for name, (_, about) in gate.CHECKS.items():
            changes = [lambda r: r.pop(name), lambda r: r[name].update(passed=False),
                       lambda r: r[name].update(open={"x": "y"}), lambda r: r[name].update(check="other")]
            if about:
                changes.append(lambda r: r[name].update(apk_sha256="f" * 64))
            if name == "build":
                changes.append(lambda r: r[name].update(unsigned_sha256="f" * 64))
            for i, change in enumerate(changes):
                r = copy.deepcopy(self.results())
                change(r)
                data, md = self.make(r)
                self.assertFalse(data["passed"], f"{name} {i}")
                self.assertIn("Do not install this build", md)

    def test_the_workflow_makes_every_result(self):
        text = (HERE.parent / ".github/workflows/aegis-release-gate.yml").read_text()
        for name in gate.CHECKS:
            self.assertRegex(text, rf"results/{name}\.json" if name != "build" else r"mv candidate/build\.json results/")
        self.assertIn('"$GITHUB_SHA" "$GITHUB_REF" out', text)
        # A later job of a repeated run could otherwise get the file of an earlier attempt.
        uploads = [x for x in re.findall(r"uses: actions/upload-artifact@.*?(?=\n      - |\n\n)", text, re.S) if re.search("name: gate-(result|candidate|codeql)", x)]
        self.assertEqual([len(uploads), sum("overwrite: true" in x for x in uploads)], [7, 7])
        # Only the jobs without repository code may write anything. A workflow that is called gets no more than its caller
        # allows, and gives each of its own jobs less.
        head, attest = text.split("\n  attest:\n")
        start, build, rest = re.split(r"\n  (?=build:|candidate:)", head)
        self.assertNotIn(": write", start + rest)
        self.assertNotIn("steps:", build)
        called, record = (HERE.parent / ".github/workflows/aegis-android-release.yml").read_text().split("\n  attest:\n")
        self.assertNotIn(": write", called)
        self.assertIn("\npermissions:\n  contents: read\n", called)
        for job in (attest, record):
            self.assertIn("if: github.ref == 'refs/heads/main' && github.event_name != 'pull_request'\n", job)
            self.assertNotIn("actions/checkout", job)
        self.assertIn('"$APK" out/app-release-unsigned.apk "$SBOM" out/aegis-sbom.json | sha256sum -c', record)
        self.assertIn("            out/app-release-unsigned.apk\n            out/aegis-sbom.json\n", record)
        # Without these two a check still passes, but looks at less.
        self.assertIn('--config "$RUNNER_TEMP/no-exceptions.toml"', head)
        self.assertIn("\n    check_screens()\n", (HERE.parent / "aegis/android/network-test/drive.py").read_text())
        self.assertIn('echo "$UNSIGNED  out/app-release-unsigned.apk" | sha256sum -c', head)

    def test_what_a_public_release_still_needs(self):
        tools = lambda *open_: {"open": dict.fromkeys(open_, "x"), "accepted": {"GHSA-1 g:t:1": "y"}}
        entry = {"unsigned_sha256": self.UNSIGNED, "apk_sha256": "e" * 64, "virustotal": "https://www.virustotal.com/gui/file/" + "e" * 64,
                 "device_tests": [{"date": "d", "by": "p", "phone": "Pixel", "android": "16", "url": "u"}], "rebuilds": [{"date": "d", "by": "q", "url": "u"}]}

        def make(recorded, found, record=None):
            r = self.results()
            r["osv"]["build_tools"] = found
            return gate.report(r, self.APK, self.UNSIGNED, self.COMMIT, "refs/heads/main", "now", record, {"releases": recorded})
        data, md = make([entry], tools())
        self.assertEqual((data["public_release"]["missing"], data["passed"]), ([], True))
        self.assertIn("Done: d, p, Pixel with Android 16, u |", md)
        for recorded, found, missing in (([], None, 4), ([], tools("GHSA-2 g:t:1"), 4), ([entry | {"unsigned_sha256": "f" * 64}], tools(), 3),
                                         ([entry | {"virustotal": None}], tools(), 1), ([entry], tools("GHSA-2 g:t:1"), 1)):
            data, md = make(recorded, found)
            # It is about later, so this copy can still be installed for testing.
            self.assertEqual((len(data["public_release"]["missing"]), data["passed"], md.count("**Not yet**")), (missing, True, missing))
        for bad in (entry | {"virustotal": "https://www.virustotal.com/gui/file/" + "a" * 64}, entry | {"apk_sha256": "e"}, entry | {"x": 1},
                    entry | {"rebuilds": [{"date": "d", "by": "", "url": "u"}]}, entry | {"device_tests": entry["rebuilds"]}):
            with self.assertRaises(gate.Bad):
                make([bad], tools())
        with self.assertRaises(gate.Bad):
            make([entry, entry], tools())
        self.assertEqual(gate.evidence(self.UNSIGNED, json.loads(gate.EVIDENCE.read_text()))["apk_sha256"], None)

    def test_real_funds_need_a_review_of_this_build_that_says_so(self):
        record = {"unsigned_sha256": self.UNSIGNED, "open_serious": 0, "date": "d", "reviewer": "r", "url": "u", "cleared_for_real_funds": True}
        for r, funds in ((record, "real funds"), (None, "test networks only"), (record | {"unsigned_sha256": "e" * 64}, "test networks only"),
                         (record | {"open_serious": 1}, "test networks only"), (record | {"cleared_for_real_funds": "yes"}, "test networks only")):
            data, md = self.make(self.results(), r)
            self.assertEqual(data["funds"], funds)
            self.assertEqual("do not use it for real funds" in md, funds != "real funds")


if __name__ == "__main__":
    unittest.main()
