#!/usr/bin/env python3
import re, sys
from pathlib import Path

FROZEN = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/frozen/Fm50Frozen.lean")
PROVED = Path("/var/tmp/fm-pre-w4-l1-fm50/formal_math/Chan/Proofs/LivenessBasics.lean")
WIT_FROZEN = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/frozen/Fm50Witnesses.lean")
WIT_REPO = Path("/var/tmp/fm-pre-w4-l1-fm50/formal_math/ChanTest/LivenessWitnesses.lean")

def extract_public_theorems(text: str):
    # Find all non-private theorems with their preceding docstring and signature up to ":= by"
    pattern = re.compile(
        r'(/--.*?-/)\n(theorem\s+([A-Za-z0-9_]+)\b.*?)(?::= by)',
        re.DOTALL,
    )
    results = []
    for m in pattern.finditer(text):
        # Ensure not preceded by "private "
        start = m.start(2)
        line_start = text.rfind("\n", 0, start) + 1
        prefix = text[line_start:start]
        if "private" in prefix:
            continue
        results.append((m.group(3), m.group(1), m.group(2), m.end()))
    return results

frozen_txt = FROZEN.read_text()
proved_txt = PROVED.read_text()

f_thms = extract_public_theorems(frozen_txt)
p_thms = extract_public_theorems(proved_txt)

print(f"Frozen theorems: {len(f_thms)}, Proved public theorems: {len(p_thms)}")
assert len(f_thms) == 27, f"Expected 27 frozen theorems, got {len(f_thms)}"
assert len(p_thms) == 27, f"Expected 27 proved public theorems, got {len(p_thms)}"

# Check no extra public declarations (def, abbrev, lemma, structure, inductive, theorem)
pub_decl_re = re.compile(r'^(theorem|def|abbrev|lemma|structure|inductive|class|instance|axiom)\s+([A-Za-z0-9_]+)', re.MULTILINE)
pub_decls = pub_decl_re.findall(proved_txt)
assert len(pub_decls) == 27, f"Extra public decls: {pub_decls}"

# Check forbidden constructs
FORBIDDEN = [
    r'\baxiom\b', r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b',
    r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
    r'\bset_option\b', r'#eval\b', r'#print\b'
]
for label, txt in [("LivenessBasics.lean", proved_txt)]:
    for pat in FORBIDDEN:
        hits = re.findall(pat, txt)
        assert not hits, f"Forbidden {pat} found in {label}: {hits}"

# Compute proof line counts and exact signature + docstring equality
lines = proved_txt.splitlines()
for idx, ((fn, fdoc, fsig, _), (pn, pdoc, psig, pend)) in enumerate(zip(f_thms, p_thms), 1):
    assert fn == pn, f"#{idx} name mismatch: {fn} != {pn}"
    assert fdoc == pdoc, f"#{idx} {fn} docstring mismatch:\nFROZEN:\n{fdoc}\nPROVED:\n{pdoc}"
    assert fsig == psig, f"#{idx} {fn} signature mismatch:\nFROZEN:\n{fsig}\nPROVED:\n{psig}"
    # Proof body lines: from line after `:= by` until next blank line or next declaration/comment
    after = proved_txt[pend:]
    body_lines = []
    for ln in after.splitlines()[1:]:
        if ln.strip() == "":
            break
        body_lines.append(ln)
    print(f"{idx:2d}. {fn:52s}  proof_lines={len(body_lines):2d}")

print("ALL 27 SIGNATURES AND DOCSTRINGS MATCH BYTE-FOR-BYTE!")
print(f"LivenessBasics.lean total lines: {len(lines)}")
if WIT_REPO.exists():
    wf = WIT_FROZEN.read_bytes()
    wr = WIT_REPO.read_bytes()
    assert wf == wr, "LivenessWitnesses.lean differs from frozen Fm50Witnesses.lean!"
    print(f"LivenessWitnesses.lean matches Fm50Witnesses.lean byte-for-byte! total lines: {len(WIT_REPO.read_text().splitlines())}")
