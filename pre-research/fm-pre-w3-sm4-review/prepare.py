from pathlib import Path
import re
D=Path("formal_math"); O=Path("../fm-pre-w3-sm3-review/formal_math")
def old(s):
 for a,b in [('RhythmPolicy','OldPolicy'),('rhythmAnchor?','old3Anchor?'),('rhythmTimeline?','old3Line?')]: s=s.replace(a,b)
 return s
for n in "Legacy SealProperties SealCausal SealAux SealFixtures CoreProof DomainProof Policy PolicyLaws MorePolicy LivePolicy Active ReadLaws Causal ExactReview".split():
 s=(O/(n+'.lean')).read_text()
 if n in "Active ReadLaws Causal ExactReview".split(): s=old(s)
 if n=="Legacy":
  t=Path("../fm-pre-w3-sm3-review/F.lean").read_text()
  t=t[t.index('inductive RhythmPolicy'):t.index('/-- 把分解')] +t[t.index('def rhythmAnchor?'):]
  s=s.replace('end Chan.Defs.Signal',old(t))
 (D/(n+'.lean')).write_text(s)
# 全文对撞，乙方点记法需指向乙方自己的换起点
a=Path("F.lean").read_text(); b=Path("N.lean").read_text()
b=b[b.index('namespace Chan.Defs.Signal'):].replace('namespace Chan.Defs.Signal','namespace Chan.Defs.Signal.N').replace('end Chan.Defs.Signal','end Chan.Defs.Signal.N')
b=b.replace('d.reorigin?', 'N.Decomposition.reorigin? d')
(D/'Collision.lean').write_text(a+'\n'+b+'\n'+Path('CompareBody.txt').read_text())
# 逐条独立战术探针
s=Path('Stmts.lean').read_text(); (D/'Stmts.lean').write_text(s)
for tac in ['rfl','decide','simp','omega','grind','aesop']:
 (D/('Probe'+tac+'.lean')).write_text(re.sub(r'\bsorry\b',tac,s))

