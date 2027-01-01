"""Test the read-only fee comparison using a loopback RPC fixture."""
import http.server
import json
from pathlib import Path
import subprocess
import sys
import threading
import unittest

import fee_preview

SCRIPT = Path(__file__).with_name("fee_preview.py")


def answer(n, rate):
    return {"jsonrpc": "2.0", "id": n, "result": {"rate": rate}}


class PreviewTests(unittest.TestCase):
    def test_cli(self):
        requests = []

        class Handler(http.server.BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_POST(self):
                requests.append((self.path, json.loads(self.rfile.read(int(self.headers["Content-Length"])))))
                self.send_response(200)
                self.end_headers()
                self.wfile.write(json.dumps([answer(6, 1000), answer(1, 1001)]).encode())

        with http.server.HTTPServer(("127.0.0.1", 0), Handler) as server:
            thread = threading.Thread(target=server.serve_forever)
            thread.start()
            try:
                out = subprocess.check_output([
                    sys.executable, str(SCRIPT), "--port", str(server.server_port),
                    "--blocks", "1", "6", "--cap-atoms", "8970"], timeout=15)
            finally:
                server.shutdown()
                thread.join()
        self.assertEqual(requests, [("/", [
            {"jsonrpc": "2.0", "method": "getfeerate", "id": n, "params": {"blocks": n}}
            for n in [1, 6]])])
        rows = json.loads(out)["estimates"]
        # 8978.97 rounds up. At the lower rate the cap is met exactly.
        self.assertEqual([(r["blocks"], r["estimated_fee_atoms"], r["estimate_within_cap"])
                          for r in rows], [(1, 8979, False), (6, 8970, True)])

    def test_wallet_limit_and_cap(self):
        for rate, above in [(99999, False), (100000, False), (100001, True)]:
            row, = fee_preview.quotes([1], [answer(1, rate)], None)
            self.assertEqual(row["above_wallet_auto_limit"], above)
            self.assertNotIn("estimate_within_cap", row)
        for cap, ok in [(0, False), (8969, False), (8970, True), (8971, True)]:
            row, = fee_preview.quotes([1], [answer(1, 1000)], cap)
            self.assertEqual(row["estimate_within_cap"], ok)

    def test_no_partial_estimates(self):
        good = answer(1, 1000)
        for replies in [[], [good], [good, good], [good, answer(3, 1000)],
                        [good, {"jsonrpc": "2.0", "id": 2, "error": {"code": -32603}}],
                        [answer(True, 1000), answer(2, 1000)]]:
            with self.assertRaises(ValueError):
                fee_preview.quotes([1, 2], replies, None)
        for rate in [0, 999, True, "1000", 1000.0, 2**64]:
            with self.assertRaises(ValueError):
                fee_preview.quotes([1], [answer(1, rate)], None)

    def test_invalid_arguments_before_rpc(self):
        for args in [["--blocks", "0"], ["--blocks", "1", "1"], ["--cap-atoms", "-1"],
                     ["--blocks", "4294967296"], ["--blocks", *map(str, range(1, 18))]]:
            result = subprocess.run([sys.executable, str(SCRIPT), *args], capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertNotIn(b"cannot compare fees", result.stderr)
            self.assertEqual(result.stdout, b"")
