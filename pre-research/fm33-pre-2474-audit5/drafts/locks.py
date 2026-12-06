from pathlib import Path
import json, hashlib
p=Path('build/formal_math')
o=json.loads((p/'statement-lock.json').read_text())
rows=[json.loads(l) for l in Path('build/lock-output.jsonl').open()]
assert rows[-1][0:2]==['result','env'] and rows[-1][-1]==59
n={r[1]:hashlib.sha256(json.dumps(r[3],ensure_ascii=False,separators=(',',':')).encode()).hexdigest() for r in rows if r[0]=='lock'}
for tag,ls in [('改',sorted(k for k in o.keys()&n.keys() if o[k]!=n[k])),('删',sorted(o.keys()-n.keys())),('增',sorted(n.keys()-o.keys()))]:
 print(tag,len(ls),'\n'+'\n'.join(ls))
print('固定锁',len(o),'重算锁',len(n))
