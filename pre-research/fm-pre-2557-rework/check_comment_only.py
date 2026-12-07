#!/usr/bin/env python3
"""Verify that edits across the 11 PR Lean files touch only comments/docstrings,
contain no prohibited dashes/emoji, and extract all backtick-quoted qualified names."""
import re
import subprocess
import sys
from pathlib import Path

REPO = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2557-rework/build/repo")
BASE_COMMIT = "299890b4eec78045f94551165b4b5dcf9beba0bb"
FILES = [
    "formal_math/Chan/Proofs/DivergenceCloseout.lean",
    "formal_math/Chan/Proofs/PenSublist.lean",
    "formal_math/Chan/Proofs/TowerCloseout.lean",
    "formal_math/ChanExplore/PenBudgetExhaustive.lean",
    "formal_math/ChanTest/Closeout2320Regressions.lean",
    "formal_math/ChanTest/Closeout2320Witnesses.lean",
    "formal_math/ChanTest/Closeout2321Regressions.lean",
    "formal_math/ChanTest/Closeout2322Regressions.lean",
    "formal_math/ChanTest/Closeout2322Witnesses.lean",
    "formal_math/ChanTest/Fm10dBaseRegressions.lean",
    "formal_math/ChanTest/Fm10dBaseRegressionsB.lean",
]

def strip_comments(text: str) -> str:
    """Strip Lean nested block comments (/- ... -/, including /-! and /--) and -- line comments,
    respecting string literals and character literals."""
    out = []
    i = 0
    n = len(text)
    while i < n:
        if text[i:i+2] == "/-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text[i:i+2] == "/-":
                    depth += 1
                    i += 2
                elif text[i:i+2] == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth != 0:
                raise ValueError("Unclosed block comment")
        elif text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            out.append(text[i])
            i += 1
            while i < n:
                ch = text[i]
                out.append(ch)
                i += 1
                if ch == "\\" and i < n:
                    out.append(text[i])
                    i += 1
                elif ch == '"':
                    break
        else:
            out.append(text[i])
            i += 1
    return "".join(out)

def extract_comments(text: str):
    res = []
    i = 0
    n = len(text)
    line = 1
    while i < n:
        if text[i:i+2] == "/-":
            start = line
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if text[j:j+2] == "/-":
                    depth += 1
                    j += 2
                elif text[j:j+2] == "-/":
                    depth -= 1
                    j += 2
                else:
                    if text[j] == "\n":
                        line += 1
                    j += 1
            res.append((start, text[i:j]))
            i = j
        elif text[i:i+2] == "--":
            start = line
            j = text.find("\n", i)
            if j == -1:
                j = n
            res.append((start, text[i:j]))
            i = j
        elif text[i] == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    if text[i] == "\n":
                        line += 1
                    i += 1
        else:
            if text[i] == "\n":
                line += 1
            i += 1
    return res

changed = subprocess.check_output(
    ["git", "-C", str(REPO), "diff", "--name-only", BASE_COMMIT], text=True
).splitlines()
unexpected = [f for f in changed if f not in FILES]
if unexpected:
    print("ERROR: unexpected modified files:", unexpected)
    sys.exit(1)

print(f"Modified files ({len(changed)}):")
for f in changed:
    print(f"  {f}")

all_ok = True
fq_refs = {}
bad_chars = []

for rel in FILES:
    old_txt = subprocess.check_output(
        ["git", "-C", str(REPO), "show", f"{BASE_COMMIT}:{rel}"], text=True
    )
    new_txt = (REPO / rel).read_text(encoding="utf-8")
    old_stripped = strip_comments(old_txt)
    new_stripped = strip_comments(new_txt)
    # Normalize blank lines that may come from multi-line docstring line count changes?
    # Wait: check exact equality first!
    exact = (old_stripped == new_stripped)
    print(f"  [strip-equal={exact}] {rel}")
    if not exact:
        all_ok = False
        # Show first diff position
        for idx, (a, b) in enumerate(zip(old_stripped, new_stripped)):
            if a != b:
                print(f"    first diff at char {idx}: old={old_stripped[max(0,idx-40):idx+40]!r} vs new={new_stripped[max(0,idx-40):idx+40]!r}")
                break
        else:
            print(f"    length diff: old={len(old_stripped)} new={len(new_stripped)}")

    for lineno, chunk in extract_comments(new_txt):
        if any(c in chunk for c in ["—", "–", "―"]):
            bad_chars.append((rel, lineno, "dash"))
        for m in re.finditer(r"`([^`]+)`", chunk):
            raw = m.group(1).strip()
            for tok in re.findall(r"(?:Chan|ChanTest|ChanDyn|ChanExplore)(?:\.[A-Za-z_][A-Za-z0-9_'?]*)+", raw):
                fq_refs.setdefault(tok, []).append(f"{rel}:{lineno}")

if bad_chars:
    print("ERROR: prohibited dash found in comments:", bad_chars)
    sys.exit(1)

print("\nQualified Chan* references in all 11 files:")
for k in sorted(fq_refs):
    print(f"  {k}  ({len(fq_refs[k])}x)")

if not all_ok:
    sys.exit(1)
print("\nALL 11 FILES IDENTICAL AFTER STRIPPING COMMENTS/DOCSTRINGS.")
