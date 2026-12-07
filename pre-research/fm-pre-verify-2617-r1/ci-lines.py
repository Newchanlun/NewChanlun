from pathlib import Path
import re, json
d=Path(__file__).parent
c=json.loads((d/'check.json').read_text()); r=json.loads((d/'run.json').read_text())
B='47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295'
H='7171ee197302ab0a101903ffd29b2ff4ec73a53e'
assert c['app']==15368 and c['head_sha']==H and c['status']=='completed'
assert r['event']=='pull_request_target' and r['databaseId']==47904927085
rows=[]
for line in (d/'ci.raw').read_text().splitlines():
 m=re.search(r'Z\s+(FM(?:_CI)? (?:PREFLIGHT_OK|MODE|RUNNER|STEP|RESULT|GREEN|RED|FAULT)\b.*)$',line)
 if m:rows.append(m[1])
print('\n'.join(rows))
(d/'ci-lines.txt').write_text('\n'.join(rows)+'\n')
assert c['conclusion']=='success'
assert any(x.startswith('FM_CI PREFLIGHT_OK ') and 'base='+B in x and 'head='+H in x for x in rows)
assert any(x.startswith('FM MODE baseline ') and all(z in x for z in ('trusted='+B,'base='+B,'head='+H)) for x in rows)
blob=(d/'runner-blob.txt').read_text().strip()
assert any(x.startswith('FM RUNNER blob='+blob) and B+':formal_math/verification/runner/run.py' in x for x in rows)
for n in range(1,8):
 assert any(re.match(fr'FM STEP {n} \w+ GREEN ',x) for x in rows)
assert any(x.startswith('FM STEP 7 ') and '3628' in x for x in rows)
assert any(x=='FM RESULT GREEN 七步全绿' for x in rows)
assert any(x.startswith('FM_CI GREEN ') and 'base='+B in x and 'head='+H in x for x in rows)

