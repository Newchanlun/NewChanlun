import json,hashlib
from pathlib import Path as P
old=json.loads(P('build/formal_math/statement-lock.json').read_text());new={}
for ln in open('build/locks.jsonl'):
 r=json.loads(ln)
 if r[0]=='result': print(r);assert r==['result','env','green',60]
 else:
  assert r[0]=='lock' and r[1] not in new
  new[r[1]]=hashlib.sha256(json.dumps(r[3],ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
print('旧锁',len(old),'重算',len(new))
for k,rows in [('改',[n for n in old.keys() & new.keys() if new[n]!=old[n]]),('删',old.keys()-new.keys()),('增',new.keys()-old.keys())]:
 print(k,len(rows)); print('\n'.join(sorted(rows)))
