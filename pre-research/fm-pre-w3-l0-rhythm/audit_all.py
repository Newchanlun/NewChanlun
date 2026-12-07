import re
from pathlib import Path

base = Path("/Volumes/AgentStorage/fm/work/w3-rhythm-proof/formal_math")
tmp = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-rhythm")

files = {
    "RhythmBasics": base / "Chan/Proofs/RhythmBasics.lean",
    "RhythmBlindDraft": base / "Chan/Proofs/RhythmBlindDraft.lean",
    "RhythmWitnesses": base / "ChanTest/RhythmWitnesses.lean",
}

banned_doc_words = ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "——", "—"]
forbidden_lean = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"set_option\s+linter", r"#eval\b", r"(?m)^(?:public\s+)?import\s+Mathlib\s*$",
]

for name, path in files.items():
    text = path.read_text()
    lines = text.splitlines()
    print(f"=== {name}: {len(lines)} lines ===")
    for pat in forbidden_lean:
        m = re.search(pat, text)
        if m:
            raise AssertionError(f"{name} matched forbidden pattern {pat}: {m.group(0)}")
    for m in re.finditer(r'/--(.*?)-/', text, re.S):
        doc = m.group(1)
        for w in banned_doc_words:
            if w in doc:
                raise AssertionError(f"{name} docstring contains banned word {w!r}: {doc.strip()}")
    if name == "RhythmBlindDraft":
        assert "[108:" not in text, "RhythmBlindDraft must not copy lesson citations!"
    pub_decls = re.findall(r'(?m)^(def|theorem|inductive|structure|abbrev)\s+(\S+)', text)
    print(f"  Public decls ({len(pub_decls)}): {[d[1] for d in pub_decls]}")

# Check RhythmBasics theorem proof line counts
rb_text = files["RhythmBasics"].read_text()
rb_lines = rb_text.splitlines()
thm_starts = []
for idx, line in enumerate(rb_lines, 1):
    m = re.match(r'^theorem\s+(\S+)', line)
    if m:
        thm_starts.append((m.group(1), idx))

print("\n=== RhythmBasics 17 theorems proof line counts ===")
for i, (tname, start) in enumerate(thm_starts):
    # find `:= by` line
    by_line = None
    for ln in range(start, len(rb_lines) + 1):
        if ":= by" in rb_lines[ln - 1]:
            by_line = ln
            break
    # find end of theorem (next blank line followed by /-- or /-! or theorem or end)
    end_bound = thm_starts[i + 1][1] - 1 if i + 1 < len(thm_starts) else len(rb_lines)
    # walk back from end_bound to find last non-empty, non-comment, non-end line of this proof
    last_code = by_line
    for ln in range(by_line + 1, end_bound + 1):
        s = rb_lines[ln - 1].strip()
        if s.startswith("/--") or s.startswith("/-!") or s == "end" or s.startswith("end "):
            break
        if s != "":
            last_code = ln
    proof_lines = last_code - by_line
    print(f"  {i+1:2d}. {tname:38s} lines {start}-{last_code} (proof body: {proof_lines} lines)")

print("\nALL STATIC AUDITS PASSED!")
