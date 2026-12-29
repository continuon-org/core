"""Mechanical checks for llmstxt.org v2.1 grammar, CITATION.cff, and continuon.org disambiguation parity."""

import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parent.parent


def read(rel: str) -> str:
    return (ROOT / rel).read_text(encoding="utf-8")


class DiscoveryV21Tests(unittest.TestCase):
    def test_llms_txt_conforms_to_v21_structure(self):
        text = read("llms.txt")
        lines = text.splitlines()
        self.assertTrue(lines and lines[0].startswith("# "), "llms.txt must start with an H1 title")
        parts = re.split(r"(?m)^## ", text)
        preamble, h2_sections = parts[0], parts[1:]
        self.assertRegex(preamble, r"(?m)^> .+", "preamble must include a blockquote summary")
        self.assertIn(
            "Base URL: https://raw.githubusercontent.com/continuon-org/core/main/",
            preamble,
        )
        self.assertIn("https://continuon.org", preamble)
        self.assertGreaterEqual(len(h2_sections), 4, "expected H2 file-list sections")

        link_bullet = re.compile(r"^- \[[^\]]+\]\(([^)]+)\)")
        for raw_sec in h2_sections:
            sec_lines = raw_sec.splitlines()
            heading = sec_lines[0].strip()
            bullets = [ln for ln in sec_lines[1:] if ln.startswith(("- ", "* "))]
            numbered = [ln for ln in sec_lines[1:] if re.match(r"^\d+\.\s", ln)]
            self.assertTrue(bullets, f"H2 section '{heading}' must contain a markdown file list")
            self.assertFalse(
                numbered,
                f"H2 section '{heading}' must not contain numbered prose checklists (use ### in preamble)",
            )
            for bullet in bullets:
                m = link_bullet.match(bullet)
                self.assertIsNotNone(
                    m,
                    f"Every bullet under H2 '{heading}' must start with a markdown hyperlink [name](url): {bullet}",
                )
                target = m.group(1).split("#", 1)[0]
                if target.startswith("./"):
                    self.assertTrue(
                        (ROOT / target[2:]).is_file(),
                        f"Broken relative file link in llms.txt H2 '{heading}': {target}",
                    )

    def test_continuon_org_and_collision_disambiguation_across_discovery_files(self):
        for rel in ("README.md", "llms.txt", "docs/names.md", "agent-manifest.json"):
            content = read(rel)
            self.assertIn("https://continuon.org", content, rel)
            for collision in ("Continuum Finance", "Core Token", "continuon.app", "continuon.ai"):
                self.assertIn(collision, content, f"{rel} must disambiguate {collision}")

        manifest = json.loads(read("agent-manifest.json"))
        proj = manifest["project"]
        self.assertEqual(proj.get("website"), "https://continuon.org")
        self.assertEqual(proj.get("ticker"), "CTN")
        self.assertTrue((ROOT / proj["names_policy"]).is_file())

        card = json.loads(read(".well-known/agent-card.json"))
        self.assertIn("continuon.org", card["description"])
        for ep in ("names", "claimCheck", "selfVerify"):
            self.assertIn(ep, card["endpoints"])

    def test_citation_cff_metadata(self):
        cff = read("CITATION.cff")
        self.assertIn("cff-version: 1.2.0", cff)
        self.assertIn('url: "https://continuon.org"', cff)
        self.assertIn('repository-code: "https://github.com/continuon-org/core"', cff)
        self.assertIn("- MIT", cff)
        self.assertIn("- Apache-2.0", cff)


if __name__ == "__main__":
    unittest.main()
