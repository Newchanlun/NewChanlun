from pathlib import Path
import re
src = Path("Fm14Stmts.lean").read_text()
head = src.split("/-! ## 对偶")[0]
rows = re.findall(r"^theorem ([^\s]+)(.*?) := by sorry",src,re.M|re.S)
assert len(rows)==29
tactics = ["rfl","decide","simp","omega","grind","aesop"]
out = [head]
for name, sig in rows:
    for tac in tactics:
        out.append(f'example{sig} := by\n  first\n  | ({tac}; done); trace "YES:{name}:{tac}"\n  | trace "NO:{name}:{tac}"; sorry\n')
out.append("end Chan.Proofs.SymmetryBasics")
Path("Probes.lean").write_text("\n".join(out))

