#!/usr/bin/env python3
from pathlib import Path
import re, sys

root = Path(__file__).resolve().parent.parent
explore_dir = root / "formal_math" / "ChanExplore" / "CleanSplit2476"
lean_files = sorted(explore_dir.glob("*.lean"))

forbidden = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.M)),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"\bextern\b")),
    ("admit", re.compile(r"\badmit\b")),
]

def strip_comments(src: str) -> str:
    # Remove block comments /- ... -/ (including nested) and line comments -- ...
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

bad = 0
print(f"=== Static Hygiene Scan ({len(lean_files)} Lean files under CleanSplit2476) ===")
for f in lean_files:
    raw = f.read_text(encoding="utf-8")
    code = strip_comments(raw)
    hits = []
    for name, pat in forbidden:
        # In AuditAllAxioms.lean, axiomInfo / isUnsafe are Lean metaprogramming API names, check strictly
        for m in pat.finditer(code):
            line_no = code[:m.start()].count("\n") + 1
            line_txt = code.splitlines()[line_no - 1]
            # allow string literals in error messages
            if '"' in line_txt and f.name == "AuditAllAxioms.lean":
                continue
            hits.append((name, line_no, line_txt.strip()))
    if hits:
        bad += len(hits)
        for name, ln, txt in hits:
            print(f"FAIL {f.name}:{ln} [{name}] {txt}")
    else:
        print(f"PASS {f.relative_to(root)}")

if bad:
    print(f"HYGIENE_RESULT=FAIL ({bad} hits)")
    sys.exit(1)
print("HYGIENE_RESULT=PASS (0 forbidden constructs in code)")
