from pathlib import Path
s=Path("Fm2596PenStmts.lean").read_text()
s=s[:s.index('/-! ## 四种状态')]
Path("Relation.lean").write_text(s+'end Chan.Proofs.PenStateMachine\n')
