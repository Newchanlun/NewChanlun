from pathlib import Path
import re, subprocess
out=Path('.lake/build/lib/lean')
seen=set()
def build(m):
 if m in seen: return
 seen.add(m)
 p=Path(m.replace('.','/')+'.lean')
 if not p.is_file(): raise RuntimeError(m)
 for dep in re.findall(r'^.*?\bimport\s+(?:all\s+)?(Chan(?:Test)?\.[\w.]+)',p.read_text(),re.M): build(dep)
 q=out/p.with_suffix('.olean')
 q.parent.mkdir(exist_ok=True,parents=True)
 if not q.exists():
  print(m,flush=True)
  subprocess.run(['lean','-o',str(q),str(p)],check=True)
for m in ['Chan.Proofs.InterfaceLaws','Chan.Proofs.CleanSplitBase','Chan.Proofs.AltBasics','Chan.Audit.Separation.CenterChoice']: build(m)
