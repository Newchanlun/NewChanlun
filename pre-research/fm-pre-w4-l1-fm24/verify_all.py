#!/usr/bin/env python3
import hashlib, re, sys
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm24/Fm24Frozen.lean").read_text(encoding="utf-8")
PROD = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm24/TrendTypeBasics.lean").read_text(encoding="utf-8")
WIT_ORIG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm24/Fm24Witnesses.lean").read_bytes()

# 1. Check witness hash
wit_sha = hashlib.sha256(WIT_ORIG).hexdigest()
assert wit_sha == "8667e7da06962026ea25c4029c898526286203cba37ba51782d111ec835582e2", f"wit sha mismatch: {wit_sha}"

# 2. Extract public section defs (lines from `@[expose] public section` to `end` in frozen)
f_exp = re.search(r"(@\[expose\] public section.*?\nend\n)", FROZEN, re.S).group(1)
p_exp = re.search(r"(@\[expose\] public section.*?\nend\n)", PROD, re.S).group(1)
assert f_exp == p_exp, "MISMATCH in @[expose] public section!"
print("OK: @[expose] public section byte-for-byte identical to Fm24Frozen.lean")

# 3. Extract all 25 theorems (docstring + signature up to `:=`) from FROZEN public section
f_pub = FROZEN.split("\npublic section\n", 1)[1]
thm_pat = re.compile(r"(/--(?:(?!-/).)*?-/)\n(theorem\s+([A-Za-z0-9_']+).*?)(?::=\s*by\n\s*sorry)", re.S)
f_thms = thm_pat.findall(f_pub)
assert len(f_thms) == 25, f"Expected 25 frozen theorems, got {len(f_thms)}"

# Check every theorem in PROD has exact docstring + signature
prod_lines = PROD.splitlines()
print(f"Total lines in TrendTypeBasics.lean: {len(prod_lines)}")
print("\nPer-theorem check and proof line counts:")
for idx, (doc, sig, name) in enumerate(f_thms, 1):
    expected_head = f"{doc}\n{sig}:="
    pos = PROD.find(expected_head)
    assert pos != -1, f"MISMATCH for theorem #{idx} {name}!\nExpected:\n{expected_head}"
    # compute proof lines
    start_line = PROD[:pos + len(expected_head)].count("\n") + 1
    # find end of theorem (next blank line followed by /--, private, theorem, /-!, or end)
    rest_lines = prod_lines[start_line - 1:]
    # Wait: start_line is the line with `:=` (1-indexed)
    # Proof spans from start_line (if term proof on same/next line) until next top-level blank line before next decl
    end_idx = len(rest_lines)
    for j in range(1, len(rest_lines)):
        if rest_lines[j] == "" and j + 1 < len(rest_lines):
            nxt = rest_lines[j + 1]
            if nxt.startswith(("/--", "/-!", "private ", "theorem ", "end")):
                end_idx = j
                break
    # Count proof lines after `:=` (or `:= by`): if `:= by` is at end of start_line, proof lines = end_idx - 1; else if single-line or term proof, count lines after `:=`
    first_after_eq = rest_lines[0].split(":=")[1].strip()
    if first_after_eq == "by":
        proof_lines = end_idx - 1
    elif first_after_eq == "":
        proof_lines = end_idx - 1
    else:
        proof_lines = end_idx
    print(f"{idx:2d}. {name:52s} | proof_lines={proof_lines:3d}")

# 4. Check NO extra public declarations in PROD
pub_decls = re.findall(r"^(?:def|theorem|lemma|abbrev|structure|inductive|class|instance|axiom|opaque)\s+([A-Za-z0-9_']+)", PROD, re.M)
expected_decls = ["IsConsolidation", "IsUptrend", "IsDowntrend", "finishedDual", "IsClassifiedChain"] + [t[2] for t in f_thms]
assert pub_decls == expected_decls, f"Public decls mismatch!\nGot: {pub_decls}\nExp: {expected_decls}"
print(f"\nOK: Exact {len(pub_decls)} public declarations (5 defs + 25 theorems), zero extras.")

# 5. Forbidden tokens scan
for tok in ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval", "import Mathlib", "——", "—"]:
    assert not re.search(rf"\b{re.escape(tok)}\b" if tok[0].isalpha() else re.escape(tok), PROD), f"FORBIDDEN token found: {tok}"
print("OK: Zero forbidden tokens or em-dashes in TrendTypeBasics.lean.")

# 6. Check module doc header for forbidden words
mod_doc = re.search(r"/-!.*?-/", PROD, re.S).group(0)
for w in ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "sorry", "占位"]:
    if w in mod_doc:
        print(f"WARNING: word '{w}' found in module doc!")
print("OK: Module doc hygiene checked.")
