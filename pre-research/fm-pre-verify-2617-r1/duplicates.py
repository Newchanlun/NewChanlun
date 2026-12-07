from gen import *
import math, collections as co
root=W/'formal_math'
dirs='Chan ChanTest ChanChallenge ChanDyn ChanExplore'.split()
base=[]
def subset(s):
 return set(x for x in re.findall(r'[\w?]+|↔|→|∃|∀|∧|∨|≠',s) if len(x)>1 or x in '↔∃∀∧∨≠')
for folder in dirs:
 for f in sorted((root/folder).rglob('*.lean')):
  if f in files:continue
  src=clean(f.read_text())
  for m in re.finditer(r'(?m)^(?:(?:@\[[^\n]*?\]|public|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([\w.?!]+)',src):
   s=src[m.end():];sig=re.split(r':=|(?m:^where\b)',s,1)[0]
   if len(sig)>4500:continue
   base.append((str(f.relative_to(root)),m[1],sig,subset(sig)))
weights=co.Counter(x for f,n,s,v in base for x in v)
idf={x:math.log((len(base)+1)/(n+1)) for x,n in weights.items()}
def weight(v):return sum(idf.get(x,8) for x in v)
def score(a,b):return weight(a&b)/max(1,weight(a|b))
print('基线手写公开定理声明',len(base))
for f in files:
 for priv,k,n,b in decls(f.read_text()):
  if k!='theorem' or priv:continue
  a=subset(stmt(b))
  rank=sorted([(score(a,q),p,t) for p,t,s,q in base],reverse=True)
  print(n, ' | '.join(f'{v:.2f} {p}:{t}' for v,p,t in rank[:3]))

