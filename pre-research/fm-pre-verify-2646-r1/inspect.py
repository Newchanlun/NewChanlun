from pathlib import Path
import re,sys,subprocess,yaml,collections,difflib,itertools
from os.path import commonprefix
git=lambda *args:subprocess.check_output(['git',*args])
base='dbb91e0d';head='e956ca00';yp='formal_math/formalization.yaml'
def blob(r,p):return git('show',r+':'+p)
a,b,c=[blob(r,yp) for r in [base,head,'6473e2fe']]
A,B,C=[yaml.safe_load(s) for s in [a,b,c]]
chs=collections.defaultdict(list)
assert len(A)==len(B)==46
rows={}
for n,(x,y) in enumerate(zip(A,B,strict=True),1):
 assert list(x)==list(y) and x['id']==y['id']==f'B-{n}'
 for k in y:
  if x[k]!=y[k]:chs[k].append(n)
seq=[1,4,5,7,8,11,12,13,14,15,16,18,19,20,21,24,25,26,28,29,31,32]
assert set(chs)=={'audit_status','history_revision','exact_proposition'}
assert chs['audit_status']==seq and chs['exact_proposition']==[16]
assert chs['history_revision']==sorted(seq+[6,9,10,17,22,37,41,43,44,45])
for n in seq:assert A[n-1]['audit_status'] is None and B[n-1]['audit_status']=='已分离'
aa=a.splitlines(keepends=True);bb=b.splitlines(keepends=True)
assert len(aa)==len(bb)
for i,(u,v) in enumerate(zip(aa,bb),1):
 if v.startswith(b'- id:'): n=int(re.search(rb'B-(\d+)',v)[1])
 if u!=v:
  k=u.split(b':')[0].strip().decode()
  assert n in chs[k] and v.split(b':')[0]==u.split(b':')[0]
  assert u.endswith(b'\n') and v.endswith(b'\n')
  style=rb'^  '+k.encode()+rb': (?:null|"[^\n]*")\n$'
  assert re.fullmatch(style,u) and re.fullmatch(style,v)
  rows[n,k]=i
assert len(rows)==sum(map(len,chs.values()))==55
out=Path(__file__).parent
with open(out/'delta.log','w') as w:
 for n,k in rows:
  if k=='audit_status':continue
  old=A[n-1][k] or '';new=B[n-1][k] or ''
  cut=len(commonprefix([old,new]))
  print(n,k,rows[n,k],f'[-{old[cut:]}][+{new[cut:]}]',file=w)
print(chs,collections.Counter(g['audit_status'] for g in A),collections.Counter(g['audit_status'] for g in B))
print('empty',[g['id'] for g in B if not g['audit_status']])
print('B42',[(g['id'],g['delivery_state']) for g in A if g['audit_status']=='已否证'])
print('draft -> head',[(x['id'],k,x[k],y[k]) for x,y in zip(C,B) for k in x if x[k]!=y[k]])
print('baseline delivery',collections.Counter(g['delivery_state'] for g in A))
hi='formal_math/HISTORY.md'
for x,y in [('6473e2fe',head),(base,head)]:
 d=list(difflib.unified_diff(blob(x,hi).decode().splitlines(),blob(y,hi).decode().splitlines(),n=0))
 print(x,'..',y,*d[2:],sep='\n')
