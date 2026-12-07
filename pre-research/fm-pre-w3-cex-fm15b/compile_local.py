from pathlib import Path
import re, sys, subprocess
out = Path('.lake/build/lib/lean')
seen=set()
def visit(mod):
    if mod in seen: return
    seen.add(mod)
    assert mod.startswith(('Chan.','ChanTest.'))
    p=Path(mod.replace('.','/')+'.lean')
    dst=(out/p).with_suffix('.olean')
    for dep in re.findall(r'(?m)^(?:(?:public|meta|private) )*import ((?:Chan|ChanTest)\.[\w.]+)',p.read_text()):
        visit(dep)
    if dst.exists(): return
    dst.parent.mkdir(parents=True, exist_ok=True)
    print(mod,flush=True)
    subprocess.run(['lean','-o',str(dst),str(p)],check=True)
for mod in sys.argv[1:]: visit(mod)

