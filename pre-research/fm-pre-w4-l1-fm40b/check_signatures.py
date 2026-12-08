#!/usr/bin/env python3
"""Verify that StructImpulseBasics.lean matches Fm40bFrozen.lean on every public declaration."""
import re
import sys
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b/frozen/Fm40bFrozen.lean")
IMPL = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm40b/NewChanlun/formal_math/Chan/Proofs/StructImpulseBasics.lean")


def extract_decls(text: str):
    """Extract top-level (non-private) def/abbrev/theorem headers (up to :=)."""
    # Strip line comments and block comments except keep newlines
    clean = re.sub(r"/-[\s\S]*?-/", "", text)
    clean = re.sub(r"--[^\n]*", "", clean)
    decls = {}
    lines = clean.splitlines()
    i = 0
    while i < len(lines):
        m = re.match(r"^(def|abbrev|theorem)\s+([A-Za-z0-9_']+)", lines[i])
        if m:
            kind, name = m.group(1), m.group(2)
            buf = [lines[i]]
            while ":=" not in buf[-1] and i + 1 < len(lines):
                i += 1
                buf.append(lines[i])
            full = " ".join(x.strip() for x in buf)
            sig = full.split(":=", 1)[0].strip()
            sig = re.sub(r"\s+", " ", sig)
            decls[name] = (kind, sig)
        i += 1
    return decls


def main():
    f_decls = extract_decls(FROZEN.read_text(encoding="utf-8"))
    i_decls = extract_decls(IMPL.read_text(encoding="utf-8"))
    f_theorems = {k: v for k, v in f_decls.items() if v[0] == "theorem"}
    i_theorems = {k: v for k, v in i_decls.items() if v[0] == "theorem"}
    print(f"Frozen total decls: {len(f_decls)} (theorems: {len(f_theorems)})")
    print(f"Impl total decls:   {len(i_decls)} (theorems: {len(i_theorems)})")
    missing = [k for k in f_decls if k not in i_decls]
    extra = [k for k in i_decls if k not in f_decls]
    mismatched = []
    for k, fv in f_decls.items():
        if k in i_decls and i_decls[k] != fv:
            mismatched.append((k, fv, i_decls[k]))
    if missing:
        print("MISSING:", missing)
    if extra:
        print("EXTRA PUBLIC DECLS:", extra)
    if mismatched:
        print("MISMATCHED SIGNATURES:")
        for k, fv, iv in mismatched:
            print(f"  {k}:\n    FROZEN: {fv}\n    IMPL:   {iv}")
    if not missing and not extra and not mismatched:
        print("ALL_SIGNATURES_EXACT_MATCH")
        return 0
    return 1


if __name__ == "__main__":
    sys.exit(main())
