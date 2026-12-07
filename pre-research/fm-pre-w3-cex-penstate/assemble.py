from pathlib import Path
stmt=Path("Fm2596PenStmts.lean").read_text()
relation=stmt[stmt.index("def allowed091"):stmt.index("/-! ## 四种状态")].rstrip()
kernel=Path("Kernel.lean").read_text().split("def jump",1)[1]
guard=Path("Guard.lean").read_text().split("def oneEvent091",1)[1].split("end Chan.Proofs.PenStateMachine")[0]
replacement=Path("Replacements.lean").read_text().split("variable (r :",1)[1].split("#check")[0]
start="import Chan.Defs.Base.Pen\nopen Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order\nnamespace Chan.Proofs.PenStateMachine\n"
counter=start+"\n"+relation+"\n\n"+"def jump"+kernel
proofs="variable {P : Type _} [LinearOrder P]\n\ndef oneEvent091"+guard+"\nvariable (r :"+replacement
Path("Handoff.lean").write_text(counter+"\n"+proofs+"end Chan.Proofs.PenStateMachine\n")
