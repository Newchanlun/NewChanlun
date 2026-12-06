import json
from pathlib import Path
from collections import Counter
def env(mode):
 out={}
 for l in Path('build/'+mode+'-env.jsonl').open():
  n,m,k,p,u,t,r=json.loads(l);out[n]=(m,k,p,u,t,r)
 return out
a,b=env('base'),env('candidate')
delta=[]
with open('logs/types.txt','w') as f:
 for m in sorted({v[0] for v in a.values()}):
  keys=[n for n,v in a.items() if v[0]==m]
  same=[n for n in keys if n in b and a[n][:5]==b[n][:5]]
  diff=[n for n in keys if n in b and a[n][:5]!=b[n][:5]]
  lost=[n for n in keys if n not in b]
  print(m,'基线条目',len(keys),'类型相同',len(same),'改变',len(diff),'消失',len(lost),file=f)
  for tag,ns in [('修改',diff),('消失',lost)]:
   for n in sorted(ns):
    print(' ',tag,a[n][1],n,file=f);delta.append(n)
print('所有旧内核声明',len(a),'修改或消失',len(delta))
with open('logs/dir-kernel.txt','w') as f:
 for n,(m,k,p,*rest) in sorted(a.items(),key=lambda i:(i[1][0],i[0])):
  if rest[-1]: print(m,k,n,file=f)
# 公理清单对新增或类型变化定理是否有漏
axs={l.split()[3] for l in Path('logs/axioms.log').read_text().splitlines() if l.startswith('AXIOM_CHECK')}
newth=[n for n,v in b.items() if v[1]=='thm' and (n not in a or n in delta)]
miss=[n for n in newth if n not in axs]
print('新增或改类型的内核定理',len(newth),'公理清单未列',len(miss))
Path('logs/ax-coverage.txt').write_text('新增或改类型定理 '+str(len(newth))+'；清单未列 '+str(len(miss))+'\n'+'\n'.join(miss))
