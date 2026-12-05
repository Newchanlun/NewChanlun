from itertools import product
from collections import Counter
from pathlib import Path
# 每一步状态由末顶点与已输出的块凸包编码组成，按原折线重数累加。
def counts(up):
 state=Counter((p,()) for p in range(4))
 for _ in range(7):
  nxt=Counter()
  for x in range(4):
   trans=Counter()
   for a,b,c in product(range(4),repeat=3):
    if not ((x<a>b<c) if up else (x>a<b>c)):continue
    trip=list(zip((x,a,b),(a,b,c)))
    if max(min(pair) for pair in trip)>min(max(pair) for pair in trip):continue
    trans[c,min(x,a,b,c)*4+max(x,a,b,c)]+=1
   for (end,prefix),mult in state.items():
    if end==x:
     for (c,code),m in trans.items():nxt[c,prefix+(code,)]+=m*mult
  state=nxt;up=not up
 final=Counter()
 for (_,codes),m in state.items():final[codes]+=m
 return final
with Path('build/inputs.txt').open('w') as f:
 for d in (1,0):
  hist=counts(bool(d))
  print('首向上',d,'粗化形态',len(hist),'底层折线',sum(hist.values()),flush=True)
  for codes,m in hist.items():print(d,m,*codes,file=f)
