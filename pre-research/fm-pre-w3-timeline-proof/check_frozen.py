#!/usr/bin/env python3
import hashlib
import re
import sys
from pathlib import Path

FROZEN_STMTS = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-timeline-proof/frozen/Fm2596TimelineFrozen.lean")
FROZEN_WIT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-timeline-proof/frozen/Fm2596TimelineWitnesses.lean")
REPO = Path("/Users/silencehan/OrbStack/ubuntu/home/silencehan/fm-tmp/fm-pre-w3-timeline-proof/repo")
PROOF_FILE = REPO / "formal_math/Chan/Proofs/RhythmTimelineBasics.lean"
WIT_FILE = REPO / "formal_math/ChanTest/RhythmTimelineWitnesses.lean"

def strip_comments(s: str) -> str:
    s = re.sub(r'/-[^!].*?-\/', '', s, flags=re.S)
    s = re.sub(r'/-!.*?-\/', '', s, flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    return s

def norm_ws(s: str) -> str:
    return re.sub(r'\s+', ' ', s).strip()

def extract_public_theorems(text: str):
    # Extract everything inside `public section` ... final `end`
    m = re.search(r'\npublic section\n(.*)\nend\n\nend Chan\.Proofs\.RhythmTimelineBasics', text, re.S)
    assert m, "public section not found"
    body = m.group(1)
    # Split into declarations starting at column 0 with `theorem `
    decls = []
    pat = re.compile(r'^(theorem\s+(\S+).*?:=\s*by)', re.M | re.S)
    # Better: find each `theorem ` at line start
    starts = [mm.start() for mm in re.finditer(r'^theorem\s+', body, re.M)]
    for idx, st in enumerate(starts):
        en = starts[idx + 1] if idx + 1 < len(starts) else len(body)
        chunk = body[st:en]
        m2 = re.match(r'^theorem\s+(\S+)(.*?):=\s*by\b', chunk, re.S)
        assert m2, f"Failed to parse theorem at chunk: {chunk[:80]}"
        name = m2.group(1)
        sig = m2.group(0)
        decls.append((name, norm_ws(strip_comments(sig))))
    return decls

def extract_expose_section(text: str):
    m = re.search(r'^(.*?\n@\[expose\] public section\n.*?\nend\n)', text, re.S)
    assert m, "expose section not found"
    return m.group(1)

frozen_txt = FROZEN_STMTS.read_text(encoding="utf-8")
proof_txt = PROOF_FILE.read_text(encoding="utf-8")

# 1. Exact check of header + @[expose] public section (4 helper defs)
f_exp = extract_expose_section(frozen_txt)
p_exp = extract_expose_section(proof_txt)
assert f_exp == p_exp, "Header / @[expose] public section differs!"
print("CHECK 1 PASS: Header, imports, and 4 @[expose] helper defs are byte-identical to frozen file.")

# 2. Check all 43 theorem signatures and docstrings
f_thms = extract_public_theorems(frozen_txt)
p_thms = extract_public_theorems(proof_txt)
assert len(f_thms) == 43, f"Expected 43 frozen theorems, got {len(f_thms)}"
assert len(p_thms) == 43, f"Expected 43 proof theorems, got {len(p_thms)}"
for i, ((fn, fs), (pn, ps)) in enumerate(zip(f_thms, p_thms), 1):
    assert fn == pn, f"Theorem #{i} name mismatch: {fn} vs {pn}"
    assert fs == ps, f"Theorem #{i} ({fn}) signature mismatch:\n  FROZEN: {fs}\n  PROOF : {ps}"
print(f"CHECK 2 PASS: All {len(p_thms)} theorem names, binders, and types match frozen file exactly.")

# 3. Check no non-private declarations outside @[expose] and the 43 theorems
priv_section = proof_txt[len(p_exp):proof_txt.index("\npublic section\n")]
priv_decls = re.findall(r'^(private\s+(?:abbrev|def|theorem|lemma|inductive|structure)\s+\S+)', priv_section, re.M)
non_priv = re.findall(r'^((?:abbrev|def|theorem|lemma|inductive|structure|instance|axiom|opaque)\s+\S+)', priv_section, re.M)
assert not non_priv, f"Found non-private declarations in private section: {non_priv}"
print(f"CHECK 3 PASS: Private section has {len(priv_decls)} private declarations and 0 public declarations.")
for d in priv_decls:
    print("  -", d)

pub_body = proof_txt[proof_txt.index("\npublic section\n") + len("\npublic section\n"):proof_txt.rindex("\nend\n\nend Chan.Proofs.RhythmTimelineBasics")]
extra_pub = re.findall(r'^((?:private\s+)?(?:abbrev|def|lemma|inductive|structure|instance|axiom|opaque)\s+\S+)', pub_body, re.M)
assert not extra_pub, f"Found unexpected declarations in public section: {extra_pub}"
print("CHECK 4 PASS: Public section contains ONLY the 43 frozen theorems.")

# 4. Forbidden tokens in RhythmTimelineBasics.lean
forbidden = [
    r'\baxiom\b', r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b',
    r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
    r'\bset_option\b', r'#eval\b', r'import\s+Mathlib\b'
]
for pat in forbidden:
    hits = re.findall(pat, strip_comments(proof_txt))
    assert not hits, f"Forbidden pattern {pat} found in RhythmTimelineBasics.lean: {hits}"
print("CHECK 5 PASS: Zero forbidden tokens/options/imports in RhythmTimelineBasics.lean.")

# 5. Witnesses byte-identical check
h_fw = hashlib.sha256(FROZEN_WIT.read_bytes()).hexdigest()
h_pw = hashlib.sha256(WIT_FILE.read_bytes()).hexdigest()
assert h_fw == h_pw, f"Witnesses SHA mismatch: {h_fw} vs {h_pw}"
print(f"CHECK 6 PASS: Witnesses file SHA-256 matches frozen file exactly: {h_pw}")
