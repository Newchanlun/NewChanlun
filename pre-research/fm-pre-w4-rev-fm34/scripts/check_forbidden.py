#!/usr/bin/env python3
"""Scan deliverable Lean files for forbidden constructs and verify theorem counts & SHA-256."""

import hashlib
import re
import sys
from pathlib import Path

FORBIDDEN = [
    (r"\bnative_decide\b", "native_decide"),
    (r"\baxiom\b", "axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bset_option\b", "set_option"),
    (r"#eval\b", "#eval"),
]


def strip_comments(text: str) -> str:
    # Remove block comments /- ... -/ (including docstrings) and line comments -- ...
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def check_file(path: Path) -> None:
    raw = path.read_text(encoding="utf-8")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    code = strip_comments(raw)
    theorems = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", code, flags=re.M)
    defs = re.findall(r"^\s*def\s+([A-Za-z0-9_']+)", code, flags=re.M)
    sorries = re.findall(r"\bsorry\b", code)
    print(f"FILE: {path.name}")
    print(f"  SHA-256: {digest}")
    print(f"  Lines: {len(raw.splitlines())}")
    print(f"  Defs ({len(defs)}): {defs}")
    print(f"  Theorems ({len(theorems)}): {theorems}")
    print(f"  sorry count (in code): {len(sorries)}")
    hits = []
    for pat, label in FORBIDDEN:
        if re.search(pat, raw):
            hits.append(f"{label} (in raw)")
        if re.search(pat, code):
            hits.append(f"{label} (in code)")
    print(f"  Forbidden hits: {hits}")
    if any("(in code)" in h for h in hits):
        sys.exit(1)


if __name__ == "__main__":
    root = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34")
    check_file(root / "Fm34Stmts.lean")
    check_file(root / "Fm34Witnesses.lean")
