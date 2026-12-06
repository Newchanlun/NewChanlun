from pathlib import Path
import re
t=Path('../fm-pre-2493-dual/REPORT.md').read_text()
t=t[t.index('#### 1. `Chan.Defs.Base.Segment`'):t.index('### 4.2')]
parts=re.split(r'(?m)^#### \d+\. `([^\x60]+)`[^\n]+\n',t)
listed={}
for m,p in zip(parts[1::2],parts[2::2]):
 names=[]
 for l in p.splitlines():
  if not l.startswith('| `'):continue
  names.extend(re.findall(r'`([^\x60]+)`',re.sub(r'（[^）]*）','',l.split('|')[1])))
 listed[m]=set(names)
actual={}
for l in Path('logs/failures.txt').read_text().splitlines():
 if l.startswith('Chan'):
  f=l.split('.lean')[0].replace('/','.');actual[f]=set()
 elif l.startswith('  '):actual[f].add(l.strip().split('（声明')[0])
for m,ns in actual.items():
 print(m,'诊断',len(ns),'有诊断但作者未列',ns-listed[m],'作者列但无独立诊断',listed[m]-ns)
 assert not ns-listed[m]
print('所有 62 个有诊断的声明均已逐名配对。')
