# 仅针对 0 至 4、九段。途径二至少七段，三段普通块之后不可能再有第二个候选途径二。
from itertools import product
from collections import Counter
def chains(p=()):
 if len(p)==10:yield p;return
 for v in range(5):
  if p and p[-1]==v: continue
  if len(p)>=2 and (v>p[-1])==(p[-1]>p[-2]):continue
  yield from chains((*p,v))
def calc(ps):
 seg=[(min(v,w),max(v,w),v<w) for v,w in zip(ps,ps[1:])]
 def core(xs):return max(x[0] for x in xs),min(x[1] for x in xs)
 def hull(xs):return min(x[0] for x in xs),max(x[1] for x in xs)
 def overlap(x,y):return x[0]<=y[1] and y[0]<=x[1]
 def window(i,e):
  if not (i+3<=e<=9):return
  g=core(seg[i:i+3])
  if g[0]>g[1] or any(not overlap(x,g) for x in seg[i+3:e]):return
  return g,hull([x for x in seg[i:e] if x[2]==seg[i][2]])
 starts=[i for i in range(7) if window(i,i+3)]
 if not starts:return
 s=starts[0]
 if window(s,s+9):return
 for r in range(s+7,10):
  for e in range(s+3,r-2):
   a=window(s,e)
   if not a:continue
   for up in (True,False):
    k=None
    for t in (e-1,e):
     if t+1>=r:continue
     x,y=seg[t:t+2];lo,hi=a[0]
     cross=(x[1]>hi if up else x[0]<lo)
     gap=(x[0]>hi if up else x[1]<lo)
     back=(y[0]>hi if up else y[1]<lo)
     if (t==e-1 or gap) and cross and back and (y[2]!=up):
      if t>=s+3:k=t
      break
    if k is None:continue
    n=next((n for n in starts if n>=k+1 and n+3<=r),None)
    b=None if n is None else window(n,r)
    if b and not overlap(a[0],b[0]) and overlap(a[1],b[1]):
     if r<9:return '短窗无构造'
     gs=[seg[i:i+3] for i in (0,3,6)]
     l,h=core([hull(g) for g in gs])
     return '有构造' if l<=h and all(i in starts for i in (0,3,6)) else '九段无构造'
    break  # 同一窗口的方向按先上后下 option 选择
c=Counter(calc(ps) for ps in chains())
print('交替共端序列',sum(c.values()),'途径二触发',sum(c.values())-c[None],dict(c))
assert (c['短窗无构造'],c['九段无构造'],c['有构造'])==(6866,164,3838)
