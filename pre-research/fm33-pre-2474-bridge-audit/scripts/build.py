from pathlib import Path
import re,subprocess
a=Path(__file__).resolve().parents[1]
src=a/'build/src'; out=a/'build/lib'
seen=set()
def make(n):
    if n in seen: return
    seen.add(n)
    rel=Path(*n.split('.')); f=(src/rel).with_suffix('.lean')
    for dep in re.findall(r'^(?:public |private |meta )*import\s+(\w+(?:\.\w+)*)', f.read_text(), re.M):
        if dep.startswith('Chan'): make(dep)
    o=(out/rel).with_suffix('.olean'); assert not o.exists()
    o.parent.mkdir(exist_ok=True,parents=True)
    print('编译',n,flush=True)
    subprocess.run(['bash',a/'scripts/env.sh','lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true','-o',o,rel.with_suffix('.lean')],check=True)
for n in ['ChanExplore.PenBridgeCore','ChanExplore.PenBridgeSegLand']: make(n)
print('成功',len(seen))
