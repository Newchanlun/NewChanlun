"""每个战术在原陈述的独立副本上尝试。done 要求无余留目标。"""
from pathlib import Path
import re
s=Path('Fm2596PenR2Stmts.lean').read_text()
prefix=s[:s.index('/-! ## 输入来自')]
sigs=list(re.finditer(r'^theorem (\w+)([\s\S]*?) := by sorry$',s,re.M))
tacs=['rfl','decide','simp','omega','grind','aesop']
body=[prefix]
for m in sigs:
    for tac in tacs:
        body += [f'-- {m[1]} {tac}', f'theorem {m[1]}_{tac}{m[2]} := by',f'  {tac}', '  done', '']
body.append('end Chan.Proofs.PenStateMachine')
Path('Probes.lean').write_text('\n'.join(body)+'\n')
