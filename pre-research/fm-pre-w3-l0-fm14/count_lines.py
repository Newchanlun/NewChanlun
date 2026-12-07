import re
from pathlib import Path

p = Path("/Volumes/AgentStorage/fm/work/w3-fm14-proof/formal_math/Chan/Proofs/SymmetryBasics.lean")
lines = p.read_text(encoding="utf-8").splitlines()

i = 0
thms = []
while i < len(lines):
    m = re.match(r"^theorem\s+(\S+)", lines[i])
    if m:
        name = m.group(1)
        start = i
        j = i
        while j < len(lines):
            # find top-level `:=` at end of signature (not inside `(P := P)` or `let xs ... :=`)
            line = lines[j]
            if not line.lstrip().startswith("let ") and " := " in line and "(P := P)" not in line:
                break
            if "(P := P)" in line and line.rstrip().endswith(":= by"):
                break
            j += 1
        eq_line = j
        k = eq_line + 1
        while k < len(lines) and lines[k].strip() != "":
            k += 1
        after_eq = lines[eq_line].rsplit(":=", 1)[1].strip()
        if after_eq in ("by", ""):
            proof_lines = k - (eq_line + 1)
        else:
            proof_lines = k - eq_line
        thms.append((name, start + 1, eq_line + 1, k, proof_lines))
        i = k
    else:
        i += 1

print(f"COUNT={len(thms)}")
for idx, (name, s, eq, e, pl) in enumerate(thms, 1):
    print(f"{idx:2d}. {name:30s} proof_lines={pl}")
