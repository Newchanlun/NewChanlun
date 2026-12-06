from pathlib import Path
import subprocess,re
root=Path(__file__).resolve().parent
src=root/'NEW4'
files={'.'.join(f.relative_to(src).with_suffix('').parts):f for folder in ('Chan','ChanTest','ChanExplore') for f in (src/folder).rglob('*.lean')}
visited=set()
def build(n):
 if n in visited:return
 f=files[n]
 for imp in re.findall(r'^(?:public )?import ([\w.]+)',f.read_text(),re.M):
  if imp in files:build(imp)
 out=(root/'private-lib'/f.relative_to(src)).with_suffix('.olean')
 out.parent.mkdir(exist_ok=True,parents=True)
 print(n,flush=True)
 subprocess.run([str(root/'lean.sh'),'-D','warningAsError=true','-o',str(out),str(f.relative_to(src))],check=True)
 visited.add(n)
for n in files:build(n)
print('全部通过',len(visited))
