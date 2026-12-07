import subprocess as sp,re,yaml
from pathlib import Path
P=Path('PR.md').read_text()
def g(r,f):return sp.check_output(['git','-C','checkout','show',r+':formal_math/'+f]).decode()
def ys(r):return {x['id']:x['history_revision'] for x in yaml.safe_load(g(r,'formalization.yaml'))}
old,new=map(ys,['HEAD^2','HEAD'])
for part in P.split('#### ')[1:]:
 i=part.split('（')[0]; blocks=re.findall(r'```text\n(.*?)\n```',part,re.S)
 if i=='B-7':
  for x,r,d in zip(blocks, ['HEAD^2','HEAD']*2,[old,new]*2):assert x in d[i] or x in g(r,'HISTORY.md')
 else:assert blocks==[old[i],new[i][len(old[i]):]] and new[i].startswith(old[i])
 print(i,'完整摘录通过')
r1=ys('405150ee'); raws={'前':r1,'后':new}
for n,line in enumerate(P.splitlines(),1):
 if not 360<n<408:continue
 if not (m:=re.search(r'改([前后])(?:（[^）]*）)?：(.*)',line)):continue
 side,txt=m.groups(); r='405150ee' if side=='前' else 'HEAD'
 if ' / ' in txt:
  parts=[v.strip().strip('`') for v in []] # Markdown code spans with terminal backticks must keep inner backticks
  def unquote(v):
   v=v.strip()
   width=2 if v.startswith('``') else 1
   return v[width:-width].strip()
  vals=[unquote(v) for v in txt.split(' / ')]
  ok=any('\n'.join(vals) in g(r,f) for f in ['Chan/Defs/Signal/Points.lean','Chan/Defs/Dynamics/Divergence.lean'])
 else:
  s=txt.strip('`')
  ok=any(all(frag in (st or '') for frag in s.split('...')) for st in raws[side].values())
 print(n,side,'匹配' if ok else '不匹配', '' if ok else txt[:220])
