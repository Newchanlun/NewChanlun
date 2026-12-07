from pathlib import Path
import re, subprocess, os, sys
root=Path.cwd()
dst=Path(sys.argv[1])
lean=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')
env=dict(os.environ, LEAN_PATH=':'.join(map(str,[root]+sorted(root.parent.glob('packages/*/.lake/build/lib/lean')))))
seen=set()
def build(name):
    if name in seen: return
    seen.add(name)
    f=Path(name.replace('.','/')+'.lean')
    if not f.is_file(): return
    for mod in re.findall(r'^(?:(?:public|meta|private) )*import ([A-Za-z0-9_.]+)',f.read_text(),re.M): build(mod)
    log=dst/(name+'.log')
    with log.open('w') as fp:
        q=subprocess.run([lean,'-DautoImplicit=false','-DrelaxedAutoImplicit=false','-Dlinter.unusedVariables=true','-o',str(f.with_suffix('.olean')),str(f)],env=env,stdout=fp,stderr=subprocess.STDOUT)
    print(name,q.returncode,flush=True)
    if q.returncode: print(log.read_text());sys.exit(q.returncode)
for module in sys.argv[2:]: build(module)
