from pathlib import Path
src = Path("Fm15AStmts.lean").read_text().split("/-! ## 单行 -/")[0]
Path("Replacements.lean").write_text(src + Path("replacement-body.txt").read_text() + "\nend Chan.Proofs.CutChainBasics\n")
