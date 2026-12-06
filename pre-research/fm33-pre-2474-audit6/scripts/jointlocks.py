from pathlib import Path as P
import json,hashlib
base=json.loads(P('build/formal_math/statement-lock.json').read_text())
def env(f):
 a={}
 for l in f.open():
  row=json.loads(l)
  if row[0]=='lock': a[row[1]]=hashlib.sha256(json.dumps(row[3],ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
  else: assert row[:3]==['result','env','green']
 return a
land=env(P('build/locks.jsonl'));joint=env(P('build/combined-locks.jsonl'))
old=json.loads(P('../fm-pre-2500-design-audit/logs/bridge-new-lock.json').read_text());bridge=base.copy()
for n,m,prev,new in old['changed']:
 assert prev==base[n];bridge[n]=new
for n in old['removed']:del bridge[n]
for n,m,new in old['added']:bridge[n]=new
def changed(a,b):return {n for n in a.keys()|b.keys() if a.get(n)!=b.get(n)}
for n,b in [('主干',base),('先 2500',bridge),('先 2474',land)]:
 print(n,'到组合：改',len([k for k in b.keys()&joint.keys() if b[k]!=joint[k]]),'删',len(b.keys()-joint.keys()),'增',len(joint.keys()-b.keys()))
print('两票锁键交集',sorted(changed(base,land)&changed(base,bridge)))
print('组合是否为两组逐键更改的并',changed(bridge,joint)==changed(base,land) and all(land.get(k)==joint.get(k) for k in changed(base,land)) and all(bridge.get(k)==joint.get(k) for k in changed(base,bridge)))
