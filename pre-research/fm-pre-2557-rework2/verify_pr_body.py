#!/usr/bin/env python3
"""Verify updated PR #2563 body invariants."""
import re
import sys
from pathlib import Path

ORIG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2557-rework2/pr2563-body-orig.md").read_text(encoding="utf-8")
NEW = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2557-rework2/pr-body-new.md").read_text(encoding="utf-8")

errors = []

for ch in ["—", "–", "―"]:
    if ch in NEW:
        errors.append(f"Prohibited dash {ch!r} found in PR body")

emoji_re = re.compile(r"[\U0001F300-\U0001FAFF\u2600-\u27BF]")
if emoji_re.search(NEW):
    errors.append("Decorative emoji found in PR body")

for pat in ["待 #2556", "待#2556", "合取入口"]:
    if pat in NEW:
        errors.append(f"Stale phrase {pat!r} found in PR body")

if not NEW.endswith("\n"):
    errors.append("PR body must end with a trailing newline")
if NEW.endswith("\n\n"):
    errors.append("PR body has multiple trailing newlines")

lines = NEW.splitlines()
if not lines or lines[-1] != "作者模型：gemini-4-neon。":
    errors.append(f"Last line mismatch: {lines[-1] if lines else None!r}")

# Check all table rows count preserved (lines 42..284 in orig)
orig_tbl = [l for l in ORIG.splitlines() if l.startswith("| ")]
new_tbl = [l for l in NEW.splitlines() if l.startswith("| ")]
if len(orig_tbl) != len(new_tbl):
    errors.append(f"Table row count changed: orig={len(orig_tbl)} new={len(new_tbl)}")

if errors:
    for e in errors:
        print("ERROR:", e)
    sys.exit(1)

print(f"OK: PR body verified ({len(lines)} lines, {len(NEW.encode('utf-8'))} bytes, {len(new_tbl)} table rows, 0 prohibited chars, 0 stale 2556/合取, valid footer).")
