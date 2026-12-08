#!/usr/bin/env python3
import hashlib
import re
import sys
from pathlib import Path

frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm23/frozen/Fm23Frozen.lean")
wit_frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm23/frozen/Fm23Witnesses.lean")
impl_path = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm23/repo/formal_math/Chan/Proofs/SameLevelNoCapBasics.lean")
wit_impl_path = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm23/repo/formal_math/ChanTest/SameLevelNoCapWitnesses.lean")

frozen_txt = frozen_path.read_text(encoding="utf-8")
impl_txt = impl_path.read_text(encoding="utf-8")

# 1. Witness byte-for-byte check
h_wf = hashlib.sha256(wit_frozen_path.read_bytes()).hexdigest()
h_wi = hashlib.sha256(wit_impl_path.read_bytes()).hexdigest()
assert h_wf == h_wi, f"Witness mismatch: {h_wf} != {h_wi}"
print(f"WITNESS_SHA256_MATCH: {h_wi}")

# 2. Extract 5 helper defs verbatim check
def extract_block(text, start_marker, end_marker):
    i = text.index(start_marker)
    j = text.index(end_marker, i)
    return text[i:j].strip()

frozen_defs = extract_block(frozen_txt, "/-! ## 一、辅助定义", "/-! ## 二、第 1 项")
impl_defs = extract_block(impl_txt, "/-! ## 一、辅助定义", "\nend\n\n/-! ## 私有辅助引理")
assert frozen_defs == impl_defs, "Helper defs block differs from frozen!"
print("HELPER_DEFS_EXACT_MATCH: OK (5 defs)")

# 3. Extract theorems (signature from 'theorem ' up to ':=')
thm_pat = re.compile(r"(?m)^(theorem\s+(\w+).*?):=", re.DOTALL)
frozen_thms = [(m.group(2), m.group(1).strip()) for m in thm_pat.finditer(frozen_txt)]
impl_thms = [(m.group(2), m.group(1).strip()) for m in thm_pat.finditer(impl_txt)]

assert len(frozen_thms) == 25, f"Expected 25 frozen theorems, got {len(frozen_thms)}"
assert len(impl_thms) == 25, f"Expected 25 public theorems, got {len(impl_thms)}"

for idx, ((fn, fs), (in_, is_)) in enumerate(zip(frozen_thms, impl_thms), 1):
    assert fn == in_, f"#{idx} name mismatch: {fn} != {in_}"
    assert fs == is_, f"#{idx} {fn} signature mismatch:\nFROZEN:\n{fs}\nIMPL:\n{is_}"

print("THEOREM_SIGNATURES_EXACT_MATCH: 25/25 OK")

# 4. Check no extra public decls in impl
# Everything in public sections must be those 5 defs or 25 theorems
pub_decl_pat = re.compile(r"(?m)^(def|abbrev|theorem|lemma|structure|inductive|class|instance|axiom|opaque)\s+(\w+)")
pub_decls = [(m.group(1), m.group(2)) for m in pub_decl_pat.finditer(impl_txt)]
expected_names = {
    "AllExtendInitialCore", "oscSeg", "oscSegsFrom", "oscAltSeq", "oscZigzag"
} | {fn for fn, _ in frozen_thms}
actual_names = {name for _, name in pub_decls}
extra = actual_names - expected_names
missing = expected_names - actual_names
assert not extra and not missing, f"Public decls mismatch: extra={extra}, missing={missing}"
print(f"PUBLIC_DECLS_EXACT: {len(pub_decls)} (5 defs + 25 theorems)")

# 5. Forbidden constructs scan
forbid_pats = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"set_option\s+linter", r"#eval\b"
]
for fp, txt in [(impl_path, impl_txt), (wit_impl_path, wit_impl_path.read_text(encoding="utf-8"))]:
    for pat in forbid_pats:
        matches = list(re.finditer(pat, txt))
        # ignore comment mentions of sorry if any? Wait: check all occurrences!
        if matches:
            print(f"NOTICE: pattern {pat} in {fp.name}: {len(matches)} matches")
            for m in matches:
                line_no = txt[:m.start()].count("\n") + 1
                line_str = txt.splitlines()[line_no - 1]
                print(f"  L{line_no}: {line_str}")

# 6. Compute proof line counts for each of the 25 theorems
lines = impl_txt.splitlines()
thm_starts = []
for idx, line in enumerate(lines):
    m = re.match(r"^theorem\s+(\w+)", line)
    if m:
        thm_starts.append((m.group(1), idx))

print("\nPROOF_LINE_COUNTS:")
for i, (name, start_idx) in enumerate(thm_starts):
    # find ':=' line
    assign_idx = start_idx
    while assign_idx < len(lines) and ":=" not in lines[assign_idx]:
        assign_idx += 1
    # find end of theorem (before next doc comment / section header / end)
    end_idx = thm_starts[i + 1][1] if i + 1 < len(thm_starts) else len(lines)
    # walk back past blank lines, doc comments, section comments, and final 'end'
    j = end_idx - 1
    while j > assign_idx:
        s = lines[j].strip()
        if s == "" or s.startswith("/--") or s.startswith("/-!") or s.startswith("end") or (
            # continuation of doc comment
            s.endswith("-/")
        ):
            j -= 1
            continue
        # check if inside a doc comment belonging to next theorem
        # simpler: find first doc comment or section comment before next theorem
        break
    # Better: scan forward from assign_idx until a line starting with '/--', '/-!', 'theorem ', 'end'
    k = assign_idx + 1
    while k < end_idx:
        s = lines[k].lstrip()
        if s.startswith("/--") or s.startswith("/-!") or s.startswith("theorem ") or s == "end":
            break
        k += 1
    while k > assign_idx + 1 and lines[k - 1].strip() == "":
        k -= 1
    proof_lines = k - assign_idx  # lines from ':=' body; if ':= by' then k - (assign_idx + 1)
    if lines[assign_idx].rstrip().endswith(":= by"):
        proof_lines = k - (assign_idx + 1)
    else:
        proof_lines = max(1, k - assign_idx - 1)
    print(f"  {i+1:2d}. {name}: {proof_lines} lines (L{start_idx+1}-L{k})")

print(f"\nFILE_LINES: SameLevelNoCapBasics.lean={len(lines)}, SameLevelNoCapWitnesses.lean={len(wit_impl_path.read_text(encoding='utf-8').splitlines())}")
