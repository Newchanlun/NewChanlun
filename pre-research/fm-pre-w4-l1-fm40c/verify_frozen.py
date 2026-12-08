import pathlib
import re
import sys

frozen_path = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40c/frozen/Fm40cFrozen.lean")
impl_path = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm40c/repo/formal_math/Chan/Proofs/ForceSpecBasics.lean")
wit_frozen = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40c/frozen/Fm40cWitnesses.lean")
wit_impl = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm40c/repo/formal_math/ChanTest/ForceSpecWitnesses.lean")

frozen_text = frozen_path.read_text()
impl_text = impl_path.read_text()

# 1. Check frozen auxiliary defs block (lines 16-64 of Fm40cFrozen.lean) appears verbatim in impl
frozen_lines = frozen_text.splitlines()
aux_block = "\n".join(frozen_lines[15:64])
assert aux_block in impl_text, "Auxiliary definitions block does not match verbatim!"
print("OK: All 9 auxiliary definitions match Fm40cFrozen.lean verbatim.")

# 2. Extract all 18 theorem headers (docstring + signature up to ':=') from frozen
thm_pattern = re.compile(r'(/-- [^\n]* -/\ntheorem [^\n]+(?:\n    [^\n]+)*?) := by sorry')
frozen_thms = thm_pattern.findall(frozen_text)
assert len(frozen_thms) == 18, f"Expected 18 frozen theorems, found {len(frozen_thms)}"

for i, sig in enumerate(frozen_thms, 1):
    name = re.search(r'theorem (\S+)', sig).group(1)
    assert (sig + " :=") in impl_text, f"Theorem #{i} ({name}) header/docstring mismatch!\nExpected:\n{sig}"
print(f"OK: All {len(frozen_thms)} theorem docstrings, names, binders, and types match Fm40cFrozen.lean verbatim.")

# 3. Check order of public declarations in impl matches frozen
pub_decl_re = re.compile(r'^(def|theorem|abbrev|structure|inductive)\s+(\S+)', re.M)
frozen_pub = pub_decl_re.findall(frozen_text)
impl_pub = pub_decl_re.findall(impl_text)
assert frozen_pub == impl_pub, f"Public declarations mismatch!\nFrozen: {frozen_pub}\nImpl:   {impl_pub}"
print(f"OK: Public declarations list ({len(impl_pub)} items: 9 defs + 18 theorems) matches exact order with zero extras.")

# 4. Check forbidden tokens
forbidden = [
    r'\baxiom\b', r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b',
    r'\bunsafe\b', r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b',
    r'set_option\s+linter', r'#eval\b', r'#print\b', r'^import\s+Mathlib\s*$'
]
for label, text in [("ForceSpecBasics.lean", impl_text), ("ForceSpecWitnesses.lean", wit_impl.read_text())]:
    for pat in forbidden:
        m = re.search(pat, text, re.M)
        assert not m, f"Forbidden pattern {pat} found in {label}: {m.group(0)}"
print("OK: Zero forbidden keywords/directives in both files.")

# 5. Check ForceSpecWitnesses.lean diff vs frozen
wf_lines = wit_frozen.read_text().splitlines()
wi_lines = wit_impl.read_text().splitlines()
assert len(wf_lines) == len(wi_lines), "Line count mismatch in ForceSpecWitnesses.lean"
diffs = [(i + 1, a, b) for i, (a, b) in enumerate(zip(wf_lines, wi_lines)) if a != b]
assert diffs == [(3, "public import Fm40cStmts", "public import Chan.Proofs.ForceSpecBasics")], f"Unexpected diffs: {diffs}"
print(f"OK: ForceSpecWitnesses.lean matches Fm40cWitnesses.lean except line 3.")

# 6. Compute proof line counts for each of the 18 theorems
impl_lines = impl_text.splitlines()
thm_starts = []
for idx, line in enumerate(impl_lines):
    m = re.match(r'^theorem (\S+)', line)
    if m:
        thm_starts.append((m.group(1), idx))

print("\nTheorem line counts (proof body lines / total decl lines):")
for k, (name, start_idx) in enumerate(thm_starts):
    # find end of theorem (next blank line followed by /--, private, theorem, or end)
    end_idx = start_idx + 1
    while end_idx < len(impl_lines):
        if impl_lines[end_idx] == "" or impl_lines[end_idx].startswith("end Chan."):
            break
        end_idx += 1
    # find line with ':= by' or ':='
    sig_end = start_idx
    while sig_end < end_idx and ":=" not in impl_lines[sig_end]:
        sig_end += 1
    body_lines = end_idx - sig_end - 1
    if body_lines == 0:
        body_lines = 1  # single-line proof after :=
    print(f"{k+1:2d}. {name}: {body_lines} lines (lines {start_idx+1}-{end_idx})")

print(f"\nTotal lines: ForceSpecBasics.lean={len(impl_lines)}, ForceSpecWitnesses.lean={len(wi_lines)}")
