from pathlib import Path
import subprocess, re, sys, os
out=Path(os.environ['ROOT'])/'oleans'
seen=set()
def build(m):
    if m in seen: return
    seen.add(m)
    p=Path(m.replace('.','/')+'.lean')
    if not p.exists():
        assert not m.startswith(('Chan.', 'ChanTest.')),m
        return
    dest=out/p.with_suffix('.olean')
    if dest.exists():return
    for dep in re.findall(r'^(?:(?:public|meta|all) )*import (?:all )?([\w.]+)',p.read_text(),re.M):
        build(dep)
    dest.parent.mkdir(parents=True,exist_ok=True)
    print('本地模块',m,flush=True)
    subprocess.run(['lean','-o',str(dest),str(p)],check=True)
for m in sys.argv[1:]: build(m)

