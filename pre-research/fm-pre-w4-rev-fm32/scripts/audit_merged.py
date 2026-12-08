#!/usr/bin/env python3
"""Static compliance and SHA-256 audit of merged Fm32Stmts.lean and Fm32Witnesses.lean."""

import hashlib
import pathlib
import re
import sys

OUT_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32")
IN_DIR = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-rev-fm32/inputs")

BANNED = [
    r"\bnative_decide\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bset_option\b",
    r"#eval\b",
]

stmts_path = OUT_DIR / "Fm32Stmts.lean"
wits_path = OUT_DIR / "Fm32Witnesses.lean"

stmts_txt = stmts_path.read_text(encoding="utf-8")
wits_txt = wits_path.read_text(encoding="utf-8")

ok = True
for label, txt in (("Fm32Stmts.lean", stmts_txt), ("Fm32Witnesses.lean", wits_txt)):
    for pat in BANNED:
        hits = re.findall(pat, txt)
        if hits:
            print(f"FAIL: banned pattern {pat} in {label}: {hits}")
            ok = False

if re.search(r"\bsorry\b", wits_txt):
    print("FAIL: sorry found in Fm32Witnesses.lean")
    ok = False

pub_stmts = re.findall(r"^theorem\s+(\S+)", stmts_txt, re.M)
pub_wits = re.findall(r"^theorem\s+(\S+)", wits_txt, re.M)
priv_wits = re.findall(r"^private\s+theorem\s+(\S+)", wits_txt, re.M)

print(f"Fm32Stmts.lean public theorems: {len(pub_stmts)}")
print(f"Fm32Witnesses.lean public theorems: {len(pub_wits)} (private helpers: {len(priv_wits)})")

assert len(pub_stmts) == 38, f"Expected 38 stmts, got {len(pub_stmts)}"
assert len(pub_wits) == 17, f"Expected 17 witnesses, got {len(pub_wits)}"

# Verify draft prefix preserved verbatim in Fm32Stmts.lean
draft_stmts = (IN_DIR / "Fm32Stmts.draft.lean").read_text(encoding="utf-8")
draft_core = draft_stmts.rsplit("\nend\n\nend Chan.Proofs.PenBasics\n", 1)[0]
assert stmts_txt.startswith(draft_core), "Draft portion of Fm32Stmts.lean was modified!"

# Verify revised 16 witnesses preserved verbatim in Fm32Witnesses.lean
rev_wits = (IN_DIR / "Fm32Witnesses.revised.lean").read_text(encoding="utf-8")
rev_core = rev_wits.rsplit("\nend\n\nend ChanTest.PenBasicsWitnesses\n", 1)[0]
assert wits_txt.startswith(rev_core), "Existing 16 witnesses of Fm32Witnesses.lean were modified!"

# Verify no em-dash / en-dash in newly added sections
added_stmts = stmts_txt[len(draft_core):]
added_wits = wits_txt[len(rev_core):]
for label, seg in (("added_stmts", added_stmts), ("added_wits", added_wits)):
    for ch in ("—", "–"):
        if ch in seg:
            print(f"FAIL: dash {repr(ch)} found in {label}")
            ok = False

for p in (stmts_path, wits_path):
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    print(f"SHA256 {p.name}: {h}")

if not ok:
    sys.exit(1)
print("AUDIT PASSED")
