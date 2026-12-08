import re
import json
from pathlib import Path

root=Path('/var/tmp/fm-pre-w4-closeout-proof/formal_math')
lock=json.loads((root/'statement-lock.json').read_text())
prefix='Chan.Proxy.'
counts=[]
for f in sorted((root/'Chan'/'Proxy').glob('*.lean')):
    names=re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive|theorem) (\S+)',f.read_text(),re.M)
    unlocked=[n.rstrip(':') for n in names if prefix+n.rstrip(':') not in lock]
    counts.append(len(unlocked))
    print(f.relative_to(root),len(names),'行首显式声明，其中',len(unlocked),'不在声明锁')
assert len(counts)==3 and sum(counts)==35
assert not any(n.startswith(prefix) for n in lock)
print('合计',sum(counts),'；声明锁 Chan.Proxy. 前缀键数 0')
