from pathlib import Path
import os,re,subprocess,sys
root=Path.cwd()
repo=Path(sys.argv[1]).resolve()
def load(m):
 out=root.joinpath(*m.split('.')).with_suffix('.olean')
 if out.exists():return
 tree=repo/('formal_lab' if m.startswith('ChanLab.') else 'formal_math')
 src=tree.joinpath(*m.split('.')).with_suffix('.lean')
 for sub in re.findall(r'^(?:public )?import ((?:Chan|ChanLab)\.[\w.]+)',src.read_text(),re.M):load(sub)
 out.parent.mkdir(parents=True,exist_ok=True)
 print(m,flush=True)
 subprocess.run([os.environ['LEAN_BIN'],'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-R',str(tree),'-o',str(out),str(src)],check=True)
for m in sys.argv[2:]:load(m)
