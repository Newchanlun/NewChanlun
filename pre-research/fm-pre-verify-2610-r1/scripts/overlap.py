from pathlib import Path
import re
p=Path('checkout/formal_math/Chan/Proofs')
def declarations(f):
 t=f.read_text(); hits=list(re.finditer(r'^private theorem (\S+)',t,re.M))
 return {m[1]:(t[:m.start()].count('\n')+1,t[m.start():].split(':= by',1)[0].strip()) for m in hits}
for target,master in [('SecondPointCandidatesMirror','DirectionReadersStructure'),('SecondPointCandidatesRules','DirectionReadersReachability')]:
 a=declarations(p/(target+'.lean'));b=declarations(p/(master+'.lean'))
 for k,(i,t) in a.items():
  n=k.removesuffix('_aux') if target.endswith('Rules') else k
  if n in b: print(f'{target}:{i}:{k}　{master}:{b[n][0]}:{n}')
