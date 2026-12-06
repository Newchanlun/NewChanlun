from pathlib import Path
import re
d=Path('logs');p=d/'extra-4-ranks.log'
first=[x for x in p.read_text().splitlines() if x.startswith('true:0 ')]
assert len(first)==1
if not (d/'shards/up-0.log').exists():
 (d/'shards/up-0.log').write_text(first[0]+'\n')
header='方向为向上:起点 总链 C4坏开放 D1坏开放 D2坏开放 D3末步改写 未用 未用 C4坏确认 C7坏确认 D1坏确认 D2坏确认 C7坏开放'
out=[]
for direction in ('up','down'):
 for x in range(4):
  lab=str(direction=='up').lower()+':'+str(x)
  ls=(d/f'shards/{direction}-{x}.log').read_text().splitlines()
  got=[l for l in ls if l.startswith(lab+' ')]
  assert len(got)==1,(lab,ls)
  vs=list(map(int,got[0].split()[1:]))
  assert len(vs)==12
  c=[int(i==x) for i in range(4)]
  nchain=0
  for n in range(1,16):
   up=(n%2==1)==(direction=='up')
   c=[sum(v for i,v in enumerate(c) if (i<j if up else j<i)) for j in range(4)]
   if n>=12:nchain+=sum(c)
  assert vs[0]==nchain,(lab,nchain,vs[0])
  out+=got
p.write_text('\n'.join([header,*out])+'\n')
