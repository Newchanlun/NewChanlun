from pathlib import Path
import re,sys,subprocess
out=Path('.lake/build/lib/lean')
seen=set()
def build(n):
    if n in seen: return
    seen.add(n)
    path=Path(n.replace('.','/')+'.lean')
    obj=out/path.with_suffix('.olean')
    if obj.exists(): return
    source=path.read_text()
    for k in re.findall(r'^(?:(?:public|meta) )*import (?:all )?(Chan(?:Test|Explore)?\.[\w.]+)',source,re.M): build(k)
    obj.parent.mkdir(exist_ok=True,parents=True)
    print(n,flush=True)
    subprocess.run(['lean','-o',str(obj),str(path)],check=True)
for n in sys.argv[1:]:build(n)
