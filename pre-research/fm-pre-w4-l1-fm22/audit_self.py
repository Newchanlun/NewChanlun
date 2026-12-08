#!/usr/bin/env python3
import hashlib
import re
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm22/frozen")
REPO = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm22/repo/formal_math")

def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

# 1. Check witness files byte-for-byte
for src_name, dst_rel in [
    ("Fm22Witnesses.lean", "ChanTest/CarryNineWitnesses.lean"),
    ("Fm22BoundaryWitnesses.lean", "ChanTest/CarryNineBoundaryWitnesses.lean"),
]:
    h1 = sha256(FROZEN / src_name)
    h2 = sha256(REPO / dst_rel)
    print(f"WITNESS {dst_rel}: match={h1 == h2} sha={h2} lines={len((REPO / dst_rel).read_text().splitlines())}")
    assert h1 == h2, f"Mismatch for {dst_rel}"

# 2. Check CarryNineBasics.lean against Fm22Frozen.lean
frozen_text = (FROZEN / "Fm22Frozen.lean").read_text()
impl_text = (REPO / "Chan/Proofs/CarryNineBasics.lean").read_text()
print(f"IMPL Chan/Proofs/CarryNineBasics.lean: lines={len(impl_text.splitlines())}")

# Extract all public def/theorem headers (doc + signature up to `:=`) from frozen
decl_re = re.compile(r"(/--.*?-/)\n((?:def|theorem)\s+\w+.*?)(?::=)", re.S)
frozen_decls = decl_re.findall(frozen_text)
print(f"Frozen declarations found: {len(frozen_decls)}")
assert len(frozen_decls) == 15, f"Expected 15 (3 defs + 12 theorems), got {len(frozen_decls)}"

for doc, sig in frozen_decls:
    name = re.search(r"(?:def|theorem)\s+(\w+)", sig).group(1)
    block = doc + "\n" + sig + ":="
    if block not in impl_text:
        print(f"MISSING EXACT MATCH for {name}!")
        raise SystemExit(1)
    else:
        print(f"EXACT MATCH: {name}")

# 3. Check no extra non-private declarations in impl_text
top_decls = re.findall(r"^(?:(private)\s+)?(def|theorem|lemma|abbrev|structure|inductive|class|instance|axiom)\s+(\w+)", impl_text, re.M)
pub_names = [name for priv, kw, name in top_decls if priv != "private"]
frozen_names = [re.search(r"(?:def|theorem)\s+(\w+)", sig).group(1) for _, sig in frozen_decls]
print(f"Public decls in impl ({len(pub_names)}): {pub_names}")
assert pub_names == frozen_names, f"Public decls mismatch: {pub_names} vs {frozen_names}"

# 4. Forbidden constructs check across all 3 files
forbidden = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"\bset_option\b", r"#eval\b", r"import\s+Mathlib\b",
]
for rel in [
    "Chan/Proofs/CarryNineBasics.lean",
    "ChanTest/CarryNineWitnesses.lean",
    "ChanTest/CarryNineBoundaryWitnesses.lean",
]:
    txt = (REPO / rel).read_text()
    for pat in forbidden:
        m = re.search(pat, txt)
        assert not m, f"Forbidden {pat} found in {rel}: {m.group(0)}"
print("FORBIDDEN CHECK: PASS")

# 5. Count proof lines for each theorem
thm_re = re.compile(r"^theorem\s+(\w+).*?:=.*?(?=^(?:/--|/-!|end\b|private\b|theorem\b))", re.M | re.S)
for m in thm_re.finditer(impl_text):
    name = m.group(1)
    body_text = m.group(0).strip()
    # Count lines after `:=`
    after = body_text.split(":=", 1)[1]
    proof_lines = len([l for l in after.splitlines() if l.strip()])
    total_lines = len(body_text.splitlines())
    print(f"PROOF_LINES {name}: proof_body_lines={proof_lines}, decl_total_lines={total_lines}")
