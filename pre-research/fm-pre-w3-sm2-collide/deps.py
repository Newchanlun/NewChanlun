from pathlib import Path
from subprocess import run
import re,os
os.chdir('formal_math')
root=Path('.lake/build/lib/lean')
def build(m):
    q=Path(m.replace('.','/'))
    src=q.with_suffix('.lean')
    dst=(root/q).with_suffix('.olean')
    if dst.exists(): return
    for n in re.findall(r'^(?:public )?import (Chan\.\S+)',src.read_text(),re.M):
        build(n)
    dst.parent.mkdir(exist_ok=True,parents=True)
    print(m,flush=True)
    run(['lean','-o',dst,src],check=True)
build('Chan.Defs.Signal.Rhythm')
