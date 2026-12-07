import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
 from 对账 import *
ssuffix={'Part1ExtremeRef':('ExtremeRef',),'Part2InternalBranch':('InternalBranch',),'Part3NestedRightEnd':('NestedRightEnd','NestedAndLimits'),'Part4BoundedTerm':('BoundedTerm','NestedAndLimits'),'Part5SmallToBig':('SmallToBig',),'Replay2479':('Replay2479',),'AuditWindows':('ExtremeRef','InternalBranch'),'AuditContracts':('NestedAndLimits','SmallToBig')}
def tokens(x):
 return re.findall(r'[\w\u2080-\u2089]+|[^\s\w]',x)
checks=0; pairs=set()
for a,v in S.items():
 if v[3]=='theorem':continue
 mod=v[0].stem
 tail=a.split('.',2)[-1] if a.startswith(('Research2556.','Audit2556.Replay2479.')) else a.partition('.')[2]
 candidates=[(b,dv) for b,dv in D.items() if b.endswith('.'+tail) and b.split('.')[-len(tail.split('.'))-1] in {x for q in ssuffix[mod] for x in ('DivergenceLimits'+q,'Fm2556'+q+'Witnesses')}]
 assert len(candidates)==1,(a,candidates)
 b,d=candidates[0]; assert b not in pairs;pairs.add(b)
 x,y=map(norm,(v[4],d[4]))
 if '.Poly.' in a: x=x.replace('mkSeg2','mkSegP')
 if '.P25.' in a or '.P21.' in a: y=re.sub(r'^(def (?:entire|single)) : ForceSpec :=',r'\1 :=',y)
 if a.endswith('Poly.steps'):y=y.replace('def steps : List (Seg ℚ) :=','def steps :=')
 if mod=='Replay2479':
  for binder in ('hge','hle','hseed'):y=y.replace('_'+binder,binder)
 assert tokens(x)==tokens(y),(a,b)
 checks+=1
print('辅助声明匹配',checks,'不重复；限定名、显式类型注解、格式、未用绑定名经归一。Poly 的两种构造器另以 Lean rfl 对拍。')
for fil,ln,vis,a,path,b in rows:
 x,y=map(norm,(S[a][4],D[b][4]))
 # 完整声明文本相同，即陈述相同；否则分离终结陈述的证明引入符并比对。
 if tokens(x)!=tokens(y):
  assert tokens(sig(x))==tokens(sig(y)),(a,b)
print('127 条陈述全部匹配；源、目的、可见性与位置见逐条去向。')
