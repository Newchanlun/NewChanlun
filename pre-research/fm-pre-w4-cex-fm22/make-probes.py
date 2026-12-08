from pathlib import Path
import re
d = Path(__file__).parent
s = (d / 'Fm22Stmts.lean').read_text()
assert s.count('  sorry\n') == 12
for t in ['rfl', 'decide', 'simp', 'omega', 'grind', 'aesop']:
    (d / f'Probe_{t}.lean').write_text(s.replace('  sorry\n', f'  {t}\n'))
w = (d / 'Fm22Witnesses.lean').read_text()
names = re.findall(r'^theorem (\w+)', w, re.M)
assert len(names) == 8
tail = '\n'.join(f'#print axioms ChanTest.CarryNineWitnesses.{n}' for n in names)
(d / 'CheckWitness.lean').write_text(w + '\n' + tail + '\n')
sn = re.findall(r'^theorem (\w+)', s, re.M)
tail2 = '\n'.join(f'#print axioms Chan.Proofs.CarryNineBasics.{n}' for n in sn)
(d / 'CheckStmts.lean').write_text(s + '\n' + tail2 + '\n')
print(len(names), len(sn))
