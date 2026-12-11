#!/usr/bin/env python3
"""从空产物目录重编冻结依赖以及技术段证明；只共享锁定的第三方库。"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ROOTS = [ROOT/'proof', ROOT/'frozen/source']
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    out=args.out.resolve()
    if out.exists() and any(out.iterdir()): parser.error('--out 须为新目录或空目录')
    out.mkdir(parents=True,exist_ok=True)
    lean = os.getenv('LEAN_BIN', str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'))
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version 4.36.0,' not in version: parser.error(version)
    pkgs=Path(os.getenv('PACKAGES_DIR','/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0')).resolve()
    libs=[out/'obj']
    for p in json.loads((ROOT/'frozen/context/lake-manifest.json').read_text())['packages']:
        path=pkgs/p['name']; lib=path/'.lake/build/lib/lean'
        if (path/'.git').exists() and subprocess.check_output(['git','-C',path,'rev-parse','HEAD'],text=True).strip()!=p['rev']:
            parser.error(f"依赖版本不符：{p['name']}")
        if lib.is_dir(): libs.append(lib)
    env=os.environ | {'LEAN_PATH':os.pathsep.join(map(str,libs))}
    pattern=re.compile(r'^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)',re.M)
    order={}
    def visit(mod):
        if mod in order:return
        rel=Path(*mod.split('.')).with_suffix('.lean')
        for r in ROOTS:
            src=r/rel
            if src.is_file():break
        else:return
        for dep in pattern.findall(src.read_text()):visit(dep)
        order[mod]=(r,rel)
    visit('KernelResult')
    with (out/'build.log').open('w',buffering=1) as log:
        def record(msg):
            print(msg,flush=True);print(msg,file=log,flush=True)
        record(version)
        for mod,(src,rel) in order.items():
            dst=libs[0]/rel.with_suffix('.olean')
            dst.parent.mkdir(parents=True,exist_ok=True)
            record(f'compile {mod}')
            t=time.monotonic()
            result=subprocess.run([lean,'-j1',*(['-M3600'] if src == ROOTS[0] else []),'-s65536','-DwarningAsError=true','-o',dst,rel],
                                  env=env,cwd=src,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if result.stdout:record(result.stdout.rstrip())
            if result.returncode:sys.exit(f'{mod}: exit {result.returncode}')
            record(f'  {time.monotonic()-t:.2f}s')
        record(f'PASS {len(order)} modules')
if __name__=='__main__':main()
