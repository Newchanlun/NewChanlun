#!/usr/bin/env python3
import re
from pathlib import Path

frozen = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm13/Fm13Stmts.lean").read_text()
impl = Path("/Volumes/AgentStorage/fm/work/w3-fm13-proof/formal_math/Chan/Proofs/HistoryBasics.lean").read_text()

def extract_public_theorems(text):
    # Match non-private theorem declarations up to `:= by`
    pattern = re.compile(r'^(?P<priv>private\s+)?theorem\s+(?P<name>[A-Za-z0-9_]+)(?P<sig>.*?):=\s*by', re.M | re.S)
    out = []
    for m in pattern.finditer(text):
        if m.group("priv"):
            continue
        name = m.group("name")
        sig = re.sub(r'\s+', ' ', m.group("sig")).strip()
        out.append((name, sig, m.start(), m.end()))
    return out

f_thms = extract_public_theorems(frozen)
i_thms = extract_public_theorems(impl)

print(f"Frozen theorems: {len(f_thms)}, Impl public theorems: {len(i_thms)}")
assert len(f_thms) == 27, f"Expected 27 frozen, got {len(f_thms)}"
assert len(i_thms) == 27, f"Expected 27 impl, got {len(i_thms)}"

# Check exact match
for idx, ((fn, fs, _, _), (in_, is_, _, _)) in enumerate(zip(f_thms, i_thms), 1):
    assert fn == in_, f"Name mismatch at {idx}: {fn} vs {in_}"
    assert fs == is_, f"Signature mismatch for {fn}:\n  frozen: {fs}\n  impl:   {is_}"
print("SIGNATURE CHECK: ALL 27 EXACT MATCH!")

# Check no other public declarations (def, lemma, abbrev, structure, class, instance, axiom, inductive)
for line_no, line in enumerate(impl.splitlines(), 1):
    m = re.match(r'^(def|lemma|abbrev|structure|class|instance|axiom|inductive)\b', line)
    assert not m, f"Unexpected public decl at line {line_no}: {line}"
print("PUBLIC DECL CHECK: NO EXTRA PUBLIC DECLARATIONS!")

# Check forbidden Lean tokens
for tok in ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval", "import Mathlib"]:
    assert re.search(rf'\b{re.escape(tok)}\b' if tok[0].isalpha() else re.escape(tok), impl) is None, f"Forbidden token found: {tok}"
print("FORBIDDEN TOKEN CHECK: CLEAN!")

# Check forbidden docstring words and em-dashes
for word in ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "—"]:
    assert word not in impl, f"Forbidden word found in file: {word}"
print("DOCSTRING WORD CHECK: CLEAN!")

# Compute proof line counts (lines after `:= by` up to next blank/comment/end)
lines = impl.splitlines()
print("\nTheorem proof line counts:")
for idx, (name, _, start, end) in enumerate(i_thms, 1):
    end_line = impl[:end].count('\n') + 1  # 1-based line containing `:= by`
    # Count non-empty lines following `:= by` until a blank line or `end `
    cnt = 0
    j = end_line  # 0-based index of line after `:= by`
    while j < len(lines):
        s = lines[j].strip()
        if s == "" or s.startswith("/--") or s.startswith("/-!") or s.startswith("end "):
            break
        cnt += 1
        j += 1
    print(f"{idx:2d}. {name}: {cnt} lines (starts after line {end_line})")
