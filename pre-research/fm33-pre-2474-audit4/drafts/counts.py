"""同长度复核两批随机样本，合入前步的短链记录，核足枚举分母。"""
from pathlib import Path
import json,re
here=Path(__file__).resolve().parents[1]
logs=here/'logs'
old=here.parent/'fm33-pre-2474-step4/logs'
def rows(name):
 return {a[0]: list(map(int,a[1:])) for s in (logs/name).read_text().splitlines() if len(a:=s.split())==13 and a[1].isdigit()}
def add(rs): return [sum(c) for c in zip(*rs)]
def dp(p,n,up=True):
 c=[1]*(p+1)
 for _ in range(n):
  c=[sum(v for x,v in enumerate(c) if (x<y if up else y<x)) for y in range(p+1)]
  up=not up
 return sum(c)
rr=rows('compare-random.log')
assert len(rr)==26
source=(old/'step4-random.log').read_text()
for key,r in rr.items():
 batch,n=key.split(':')
 line=next(x for x in source.splitlines() if x.startswith(f'[RND {batch} n={n}]'))
 m=[int(re.search(k+r'=(\d+)',line)[1]) for k in ['total','diffN','GN_rw','GB_rw','C4','C7','D1','D2']]
 assert m==[r[i] for i in [0,3,5,6,7,8,9,10]], (key,m,r)
 assert r[4]==0
r8=add([v for k,v in rr.items() if k.startswith('P8:')])
r16=add([v for k,v in rr.items() if k.startswith('P16:')])
r=add([r8,r16])
a=rows('compare-11.log');assert len(a)==12
eleven=add(a.values())
assert eleven[0]==2*dp(5,11)==8854588
prev=sum(2*dp(5,n) for n in range(1,11))
assert prev==3523034
log10=(old/'step4-exhaust-10.log').read_text()
log11=(old/'step4-exhaust-11.log').read_text()
for q in [log10,log11]:
 assert all(int(m[1])==0 for m in re.finditer(r'Diff GateNext vs C7: rewrites=\d+ diffFull=(\d+)',q))
 assert q.count('Diff GateNext vs C7:')>0
historical=(here.parent/'fm33-pre-2474-audit2/logs/enum.log').read_text()
assert 'diffSegFull=0 diffSegConf=0 diffRowFull=19544' in historical
x=rows('extra-4-ranks.log'); assert len(x)==8
ext=add(x.values())
lengths=[2*dp(3,n) for n in range(12,16)]
assert sum(lengths)==ext[0]
print('随机列：总链、D3异Next、D3异C7、Next异C7、D3末步改写、Next末步改写、Both末步改写、C4坏确认段、C7坏确认段、D1坏确认段、D2坏确认段、C7坏开放段')
for nam, v in [('P8',r8),('P16',r16),('两批合计',r)]: print(nam,*v)
print('第十一笔全域，实际计数列为总链和 D3 异 C7，其他列未测：',eleven[0],eleven[2])
print('六价位一至十一笔总链、D3异Next、D3异C7、Next异C7：',prev+eleven[0],eleven[2],eleven[2],0)
print('四价位从十二至十五笔各分母：',*lengths)
print('扩展列：总链、C4坏开放、D1坏开放、D2坏开放、D3末步改写、未用、未用、C4坏确认、C7坏确认、D1坏确认、D2坏确认、C7坏开放')
print('扩展合计',*ext)
