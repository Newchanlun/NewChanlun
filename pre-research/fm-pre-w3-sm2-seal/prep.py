from pathlib import Path
import re
D=Path('formal_math')
def new(src,dest):
 t=Path('collide',src+'.lean').read_text().replace('public import Comparison','public import Chan.Defs.Signal.RhythmTimeline').replace('public import RhythmWitnesses','public import ChanTest.RhythmWitnesses').replace('import Fixtures','import SealFixtures').replace('import Properties','import SealProperties').replace('F.Decomposition.reorigin?', 'Decomposition.reorigin?').replace('F.','')
 (D/(dest+'.lean')).write_text(t)
for a,b in [('Fixtures','SealFixtures'),('Properties','SealProperties'),('Causal','SealCausal'),('Witnesses','SealWitnesses')]:new(a,b)
t=Path('Fm2596TimelineStmts.lean').read_text()
for tac in ('rfl','decide','simp','omega','grind','aesop'):
 (D/('Probe'+tac+'.lean')).write_text(re.sub(r':= by\s+sorry',':= by '+tac,t))
(D/'SealAux.lean').write_text(t.split('end\n\npublic section')[0]+'end\nend Chan.Proofs.RhythmTimelineBasics\n')

