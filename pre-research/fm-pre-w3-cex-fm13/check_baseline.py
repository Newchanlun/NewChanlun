from pathlib import Path
import re,subprocess
root=Path('build/formal_math')
done={'Chan.Defs.Path.History'}
def compile_local(mod):
    if mod in done:return
    if not mod.startswith(('Chan.','ChanTest.')):return
    rel=Path(mod.replace('.','/')+'.lean')
    src=(root/rel).read_text()
    for m in re.findall(r'^(?:(?:public|meta) )*import ([A-Za-z0-9_.]+)',src,re.M):
        compile_local(m)
    out=Path('.lake/build/lib/lean')/rel.with_suffix('.olean')
    (root/out.parent).mkdir(parents=True,exist_ok=True)
    subprocess.run(['orb','bash','lean-orb.sh','-o',str(out),str(rel)],check=True)
    done.add(mod)
compile_local('ChanTest.Closeout2320Regressions')
subprocess.run(['orb','bash','lean-orb.sh','../../Baseline.lean'],check=True)
