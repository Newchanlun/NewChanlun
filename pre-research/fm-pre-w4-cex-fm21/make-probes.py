from pathlib import Path
import re
d=Path(__file__).parent
s=(d/'Fm21Stmts.lean').read_text()
for t in ['rfl','decide','simp','omega','grind','aesop']:
    (d/('Probe_'+t+'.lean')).write_text(s.replace('  sorry','  '+t))
w=(d/'Fm21Witnesses.lean').read_text()
names=re.findall(r'^theorem (\w+)',w,re.M)
(d/'CheckWitness.lean').write_text(w+'\n'+'\n'.join('#print axioms ChanTest.LevelTowerWitnesses.'+n for n in names)+'\n')
