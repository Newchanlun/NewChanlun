from pathlib import Path
import re
from collections import defaultdict
root=Path('formal_math')
p=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2636-r2/local-rebuild.log').read_text()
cmd=next(l for l in p.splitlines() if 'lake build' in l)
targets=re.findall(r'Chan\.Audit\.[\w.]+',cmd)
ds={}; r=defaultdict(set)
for file in (root/'Chan').rglob('*.lean'):
 m='.'.join(file.relative_to(root).with_suffix('').parts)
 imports=re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',file.read_text(),re.M)
 ds[m]=imports
 for name in imports:r[name].add(m)
def visit(ms):
 seen=set();todo=list(ms)
 while todo:
  m=todo.pop()
  if m not in seen:seen.add(m);todo.extend(ds.get(m,[]))
 return seen
closure=visit(targets)
for m in targets[:4]:print('直接导入',m,*sorted(r[m]))
for m in sorted(set().union(*(r[x] for x in targets[:4]))):print('本机七个目标的导入闭包内',m,m in closure)
print('编译目标',len(targets),*targets)
