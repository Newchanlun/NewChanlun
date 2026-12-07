from pathlib import Path
p=Path("formal_math/ReviewSweep.lean")
s=p.read_text().replace("stat := {stat with posJudge", "stat := {stat with\n      posJudge").replace("  return {stat with witnesses, positive","  return {stat with\n    witnesses, positive")
p.write_text(s)
p=Path("prepare.py")
p.write_text(p.read_text().replace('"Aux.lean"','"StmtHelpers.lean"'))
