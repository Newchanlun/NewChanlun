import re
from pathlib import Path

p = Path("/Volumes/AgentStorage/fm/work/w3-fm14-proof/formal_math/Chan/Proofs/SymmetryBasics.lean")
text = p.read_text(encoding="utf-8")
lines = text.splitlines()

# Check forbidden Lean tokens
forbidden_code = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"\bset_option\b", r"#eval", r"^\s*(public\s+)?import\s+Mathlib\s*$",
]
for pat in forbidden_code:
    for i, line in enumerate(lines, 1):
        if re.search(pat, line):
            print(f"FORBIDDEN_CODE {pat} at line {i}: {line}")

# Check forbidden doc words
forbidden_doc = ["全部", "均", "最小", "主干已有", "本 PR", "—", "反例搜索因此完备"]
for w in forbidden_doc:
    for i, line in enumerate(lines, 1):
        if w in line:
            print(f"FORBIDDEN_DOC {w!r} at line {i}: {line}")

for i, line in enumerate(lines, 1):
    if "仅当" in line:
        print(f"CHECK_JINDANG line {i}: {line}")

# Count proof lines for each public theorem
i = 0
thms = []
while i < len(lines):
    m = re.match(r"^theorem\s+(\S+)", lines[i])
    if m:
        name = m.group(1)
        start = i
        # find :=
        j = i
        while j < len(lines) and ":=" not in lines[j]:
            j += 1
        eq_line = j
        # find end of theorem (next blank line followed by /--, theorem, private, end, /-!)
        k = eq_line + 1
        while k < len(lines):
            if lines[k].strip() == "":
                break
            k += 1
        # Check if proof starts on same line after :=
        after_eq = lines[eq_line].split(":=", 1)[1].strip()
        if after_eq == "by":
            proof_lines = k - (eq_line + 1)
        elif after_eq == "":
            proof_lines = k - (eq_line + 1)
        else:
            # e.g. `:= rfl` or `:= by decide`
            proof_lines = k - eq_line
        thms.append((name, start + 1, eq_line + 1, k, proof_lines))
        i = k
    else:
        i += 1

print(f"TOTAL_PUBLIC_THEOREMS={len(thms)}")
for name, s, eq, e, pl in thms:
    print(f"{name:30s} lines={s}-{e} proof_lines={pl}")
