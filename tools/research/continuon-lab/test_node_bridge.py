"""Loopback RPC contract fixture, NOT a real node."""
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
from pathlib import Path
import subprocess
import sys
import threading
import unittest

import node_bridge as bridge


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.server.calls.append((self.path, request))
        payload = json.dumps({"id": request["id"], "jsonrpc": "2.0",
                              "result": self.server.results.get(request["method"])}).encode()
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)


class LocalRPC(unittest.TestCase):
    def setUp(self):
        server = HTTPServer(("127.0.0.1", 0), Handler)
        self.addCleanup(server.server_close)
        self.calls = server.calls = []
        self.port = server.server_port
        self.results = server.results = {
            "getchainspec": {"network": "regtest", "genesis_id": bridge.GENESIS},
            "getchaininfo": {"genesis_id": bridge.GENESIS, "height": 0, "tip": bridge.GENESIS},
            "getworkabove": {"blocks": 1},
        }
        thread = threading.Thread(target=server.serve_forever, args=(.01,), daemon=True)
        thread.start()
        self.addCleanup(thread.join)
        self.addCleanup(server.shutdown)

    def test_cli_and_binding(self):
        cli = [sys.executable, str(Path(__file__).with_name("run.py")), "evidence",
               "--node-port", str(self.port), "--json"]
        report = json.loads(subprocess.check_output(cli, timeout=20))
        self.assertTrue(bridge.verify(report))
        self.assertEqual(self.calls, [
            ("/", {"jsonrpc": "2.0", "id": 1, "method": method, "params": params})
            for method, params in [("getchainspec", {}), ("getchaininfo", {}),
                                   ("getworkabove", {"block_id": bridge.GENESIS})]])
        report["results"].clear()
        self.assertFalse(bridge.verify(report))
        self.results["getchainspec"]["network"] = "mainnet"
        refusal = subprocess.run(cli, capture_output=True, timeout=20)
        self.assertEqual(refusal.returncode, 1)
        self.assertNotIn("node", json.loads(refusal.stdout))

    def test_wrong_chain_or_moving_tip(self):
        for key, value in (("genesis_id", "a"*64), ("height", False), ("height", 1),
                           ("tip", "0"*64), ("tip", "not hex")):
            info = self.results["getchaininfo"]
            old, info[key] = info[key], value
            with self.assertRaises(ValueError):
                bridge.attach({"ok": True}, self.port)
            info[key] = old
        info.update(height=1, tip="a"*64)
        self.assertEqual(bridge.attach({"ok": True}, self.port)["height"], 1)
        for active in (None, {"blocks": 2}, {"blocks": True}):
            self.results["getworkabove"] = active
            with self.assertRaises(ValueError):
                bridge.attach({"ok": True}, self.port)
