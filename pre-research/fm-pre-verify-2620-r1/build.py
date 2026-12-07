from pathlib import Path
import os, re, sys, subprocess
out=Path.cwd()/'.lake/build/lib/lean'
out.mkdir(parents=True,exist_ok=True)
deps=sorted(Path('.lake/packages').glob('*/.lake/build/lib/lean'))
os.environ['LEAN_PATH']=':'.join(str(p.resolve()) for p in [out,*deps])
built=set()
def visit(src):
    for name in re.findall(r'^\s*(?:(?:public|meta|private)\s+)*import\s+([\w.]+)',src.read_text(),re.M):
        if name.split('.')[0] not in ('Chan','ChanTest') or name in built: continue
        built.add(name)
        mod=Path(name.replace('.','/')).with_suffix('.lean')
        visit(mod)
        olean=(out/mod).with_suffix('.olean')
        if olean.exists(): continue

        olean.parent.mkdir(parents=True,exist_ok=True)
        print('编译',name,flush=True)
        subprocess.run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',str(olean),str(mod)],check=True)
src=Path(sys.argv[1])
visit(src)
subprocess.run(['lean',str(src)],check=True)
