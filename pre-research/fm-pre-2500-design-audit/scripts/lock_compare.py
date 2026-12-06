import json
from pathlib import Path
def load(s):return json.loads(Path(s).read_text())
def sets(j):
 return {k:set(v if k=='removed' else a[0] for a in [] for v in []) for k in []} if not j else {k:set((r if k=='removed' else r[0]) for r in j[k]) for k in ['changed','removed','added']}
cases=[('送审推荐补丁','logs/locks.json','../fm-pre-2500-design/logs/lock-proto.json'),('此前小修','logs/small-artifact.json','../fm-pre-2493-dual-audit/logs/lock-small.json'),('三值无证书','logs/nocert-artifact.json','../fm-pre-2500-design/logs/lock-proto-nocert.json')]
for tagged,left,right in cases:
 a,b=load(left),load(right)
 print(tagged,*(len(a[k]) for k in ('changed','removed','added')))
 for k in ('changed','removed','added'):assert a[k]==b[k]
 print('与有来源的对照清单逐名逐值相同')
for a,b in [('small-artifact','nocert-artifact'),('nocert-artifact','locks')]:
 x,y=sets(load('logs/'+a+'.json')),sets(load('logs/'+b+'.json'))
 print(a,'与',b)
 for k in x:print(k,'仅前',sorted(x[k]-y[k]),'仅后',sorted(y[k]-x[k]))
