"""从冻结基线 Git 对象及随包研究源码重编；仅第三方依赖使用预编译缓存。"""
import os, re, subprocess, sys, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent
repo = Path(os.environ['NEWCHANLUN']).resolve()
base = '3e405c318cab255d489c39f8c11a07b8232dd5b7'
bridge = '95004c33882400f2cf3a0cca7ea2854e1e0ff771'
lean = Path(os.environ.get('LEAN', Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'))
gold = Path(os.environ.get('LAKE_PACKAGES','/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0'))
ver = subprocess.check_output([lean,'--version'],text=True).strip()
if 'version 4.36.0,' not in ver: sys.exit(ver)
print(ver, base, bridge, sep='\n', flush=True)
def gitfile(rev,path):
    return subprocess.check_output(['git','-C',repo,'show',rev+':'+str(path)])
with tempfile.TemporaryDirectory(prefix='replay-',dir=here) as td:
    tmp=Path(td); lib=tmp/'lib'; src=tmp/'src'; seen=set()
    env={**os.environ,'LEAN_PATH':os.pathsep.join([str(lib),*map(str,sorted(gold.glob('*/.lake/build/lib/lean')))])}
    def build(m):
        if m in seen: return
        path=Path(*m.split('.')).with_suffix('.lean')
        if m.startswith('Yi'): data=(here/'src'/path).read_bytes()
        elif m.startswith('Nine'): data=(here/'ref'/path).read_bytes()
        else: data=gitfile(base,Path('formal_lab' if m.startswith('ChanLab.') else 'formal_math')/path)
        for dep in re.findall(rb'^(?:(?:public|private|meta) )*import ((?:Chan\.|ChanTest\.|ChanLab\.|Nine|Yi)[A-Za-z0-9_.]+)',data,re.M):
            build(dep.decode())
        file=src/path; obj=(lib/path).with_suffix('.olean')
        file.parent.mkdir(parents=True,exist_ok=True); obj.parent.mkdir(parents=True,exist_ok=True); file.write_bytes(data)
        args=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        if m.startswith(('Nine','Yi')): args+=['-DwarningAsError=true']
        print(m,flush=True)
        subprocess.run([lean,'-j1',*args,'-R',src,'-o',obj,file],env=env,check=True)
        seen.add(m)
    for name in sys.argv[1:] or ['YiConsumer']: build(name)
    print('完成源码重编：',len(seen),'个模块',flush=True)
