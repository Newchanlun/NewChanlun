"""在 Orb 内只精化本任务的源码。外部依赖仅从已编译目录读取。"""
import os, re, subprocess, sys
from pathlib import Path
root = Path(__file__).resolve().parent
src = root / 'build/formal_math'
lib = src / '.lake/build/lib/lean'
lib.mkdir(parents=True, exist_ok=True)
pkgs = sorted((src / '.lake/packages').glob('*/.lake/build/lib/lean'))
assert (src / '.lake/packages/mathlib/.lake/build/lib/lean') in pkgs
bin = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
env = dict(os.environ, LEAN_PATH=':'.join(map(str,[lib,*pkgs])), LEAN_NUM_THREADS='4')
def run(args,cwd):
    subprocess.run([bin,*map(str,args)],cwd=cwd,env=env,check=True)
def build(mod):
    rel = Path(*mod.split('.'))
    o = (lib/rel).with_suffix('.olean')
    if o.exists(): return
    s = (src/rel).with_suffix('.lean')
    if not s.exists(): raise ValueError(mod)
    for dep in re.findall(r'^(?:public )?(?:meta )?import (Chan(?:\.\w+)+)', s.read_text(), re.M):
        build(dep)
    print(mod,flush=True)
    o.parent.mkdir(parents=True, exist_ok=True)
    run(['-o',o,s.relative_to(src)],src)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        if arg.startswith('Chan.'): build(arg)
        elif arg.startswith('+'):
            name = arg[1:];run(['-o',lib/(name+'.olean'), name+'.lean'],root)
        else: run([arg],root)

