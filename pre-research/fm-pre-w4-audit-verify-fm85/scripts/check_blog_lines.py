#!/usr/bin/env python3
from pathlib import Path
import re

REPO = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/repo")
BLOG = REPO / "docs/chanlun/text/blog"

def get_blog(lesson):
    matches = list(BLOG.glob(f"{lesson}-*.md"))
    assert len(matches) == 1, f"Expected 1 file for {lesson}, got {matches}"
    lines = matches[0].read_text(encoding="utf-8").splitlines()
    body_end = next((i for i, l in enumerate(lines, 1) if "↑正文" in l), None)
    return matches[0].name, lines, body_end

# Check context around all lessons referenced in the 9 cases + B-44 + B-45
checks = [
    ("024", [36, 40, 50, 52, 56, 68, 70, 72]),
    ("056", [64, 74]),
    ("057", [28, 30, 32, 36, 40, 42, 48]),
    ("054", [20, 22, 24, 30, 32, 34, 38, 50, 52, 54, 56, 58, 64, 72, 76, 176, 178, 196, 198]),
    ("081", [22, 26, 30, 34, 36, 78, 108, 110]),
    ("102", [48, 340, 346, 350, 352, 424, 426]),
    ("069", [20, 34, 38, 44]),
    ("078", [40, 42, 44, 50]),
    ("105", [516, 518, 520, 526]),
    ("108", [176, 178, 180]),
]

for lesson, lnos in checks:
    fname, lines, body_end = get_blog(lesson)
    print(f"\n=== {fname} (total={len(lines)}, body_end={body_end}) ===")
    for n in lnos:
        if 1 <= n <= len(lines):
            print(f"  {lesson}:{n} | {lines[n-1]}")
        else:
            print(f"  {lesson}:{n} | <OUT OF RANGE>")
