from functools import lru_cache
from pathlib import Path
@lru_cache(None)
def ways(x,up,n):
 if not n:return 1
 return sum(ways(y,not up,n-1) for y in range(6) if (y>x if up else y<x))
def pick(k):
 v=[]
 for j in range(12):
  for y in range(6):
   if j and not (y>v[-1] if j%2 else y<v[-1]):continue
   block=ways(y,j%2==0,11-j)
   if k<block: v.append(y);break
   k-=block
 return v
tot=sum(ways(i,True,11) for i in range(6))
with open('tmp/sample.txt','w') as f:
 for k in range(96,tot,257):
  v=pick(k); f.write(' '.join(map(str,v))+'\n')
print('每向全量',tot,'每向样本',len(range(96,tot,257)))
