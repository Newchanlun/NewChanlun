import json,re
from pathlib import Path
from datetime import datetime,timezone
head='4e848488cffcc345963be9565e85a2dec3378778'
base='dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7'
mirror='2610177d7bec9214642163bec6fc384dae4c3a7f'
rec=[json.loads(s) for s in Path('checks.final.jsonl').read_text().splitlines()]
assert len(rec)==2
d={e['name']:e for e in rec}
for c in rec: assert c['app']==15368 and c['head_sha']==head and c['status']=='completed' and c['conclusion']=='success',c
assert d['formal-math-pr']['id']==147028692112 and d['DevSkim']['id']==147028691397
rt=json.loads(Path('run.json').read_text())
assert rt['id']==47933729532 and rt['event']=='pull_request_target' and rt['head_sha']==head
t=(Path.home()/'OrbStack/ubuntu/var/tmp/verify-2620-r1/托管原始日志.txt').read_text()
lines=[]
for l in t.splitlines():
    m=re.search(r'\b(FM_CI (?:PREFLIGHT_OK|GREEN)\b.*|FM (?:MODE|RUNNER|STEP [1-7]|RESULT)\b.*)',l)
    if m: lines.append(m[1])
for prefix in ['FM_CI PREFLIGHT_OK','FM_CI GREEN','FM MODE']:
    assert any(l.startswith(prefix) and 'base='+base in l and 'head='+head in l for l in lines)
assert any(l.startswith('FM MODE baseline trusted='+base) for l in lines)
assert any(l.startswith('FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from='+base) for l in lines)
for i in range(1,8):
    assert any(re.match('FM STEP '+str(i)+r' \S+ GREEN ',l) for l in lines)
assert any(l.startswith('FM STEP 1 ') and 'role=decl' in l for l in lines)
assert any(l.startswith('FM STEP 7 ') and '151 个模块，3664 条锁行' in l for l in lines)
assert any(l.startswith('FM RESULT GREEN') for l in lines)
ev='\n'.join(lines)
Path('托管闸门摘录.txt').write_text(ev+'\n')
s=Path('评论草稿.md').read_text()
s=s.replace('{{GATE}}','事件 `pull_request_target`；App `15368`，`completed/success`，检查所报头与绑定相同。以下为 `gh run view --job 147028692112 --log` 取到的原始消息，只去掉了 Actions 的作业名、步骤名和时间戳。\n\n\u0060\u0060\u0060text\n'+ev+'\n\u0060\u0060\u0060\n')
s=s.replace('{{DEVSKIM}}','App `15368`，`completed/success`，所报头与绑定相同').replace('{{MIRROR}}',mirror)
Path('待发布评论.md').write_text(s)
print(ev)
