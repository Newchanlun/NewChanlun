from pathlib import Path
qnames=['79_upper','79_lower','79_lower_mod','81_1a','81_2a','81_1d','81_2d','81_1g','81_2g']
three='[(0,3,some .noGap),(3,8,some .noGap),(8,11,none)]'
two='[(0,3,some .noGap),(3,10,none)]'
one='[(0,9,none)]'
ff='[(0,3,some .secondFractal),(3,6,some .noGap),(6,9,none)]'
rows=[three,two,three,one,one,one,one,ff,ff]
s='''import ChanTest.Step5CompareA
import ChanTest.Step5Table26
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 FM33.SegMin FM33.SegMin.Main FM33.Step5.CompareA FM33.Step5
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
'''
for n,row in zip(qnames,rows):
 s+=f'theorem nine_{n} : projSegs (segMinTrace q{n} 0) = {row} := by decide +kernel\n'
s+='''
def strictMin (ps : List (Pen ℚ)) :=
  projRows (walkTieL reduceB1Strict (0+·) ps ps.length)
theorem strictMin_nineWitness :
    strictMin pCause2_9 = [(0,3,some .noGap),(3,6,some .noGap),(6,9,none)] ∧
    runSegMin pCause2_9 0 = [(0,3,some .noGap),(3,8,none)] := by
  constructor <;> decide +kernel
'''
import re
qs=re.findall(r'^def (q\w+) *: List \(Pen ℚ\)', Path('NEW4/ChanTest/Table2474Input.lean').read_text(),re.M)
s+='theorem strictMinOn26 :\n    '+' ∧\n    '.join(f'strictMin {q} = runSegMin {q} 0' for q in qs)+' := by repeat (first | apply And.intro | decide +kernel)\n'
s+='def oldDiffCells := ['+', '.join(f'("{q}", {q})' for q in qs)+']\n'
s+='''#eval oldDiffCells.map fun (q,ps) => (q, decide (runC8 ps 0 ≠ runSegMin ps 0), decide (runC8b ps 0 ≠ runSegMin ps 0))
'''
Path('drafts/Witnesses.lean').write_text(s)
