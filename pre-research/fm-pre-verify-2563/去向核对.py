from compare import *
from collections import Counter,defaultdict
def sh(x):return x.full.split('.',1)[1] if '.' in x.full else x.full
for f,dirname in [('2322/Regression.lean','Closeout2322Regressions'),('2321/Regression.lean','Closeout2321Regressions'),('2320/Regressions.lean','Closeout2320Regressions')]:
 print(f)
 for x,y in pairs:
  if str(x.f.relative_to(src))!=f or x.private: continue
  if f=='2322/Regression.lean': 
   assert y.n==x.n or x.n.startswith('匿名')
  else:
   assert any(('`'+x.n+'`' in l.split('|')[1] and '`'+y.n+'`' in l.split('|')[3]) for l in pr.splitlines() if l.startswith('|') and len(l.split('|'))>3)
  print(sh(x),sh(y))
with open('配对.txt','w') as o:
 for x,y in pairs:
  print(x.f.relative_to(src),x.i,x.full,('私有' if x.private else '源断言'),y.f.relative_to(root),y.i,y.full,sep='\t',file=o)
