"""从冻结 Git 基线及随包源码复编；只需 Lean 4.36.0 与配套 mathlib，输出由 OUT 指定。"""
from pathlib import Path
import os,sys,re,subprocess
here=Path(__file__).resolve().parent
out=Path(os.environ['OUT']).resolve();out.mkdir(parents=True,exist_ok=False)
repo=Path(os.environ['REPO_DIR']).resolve()
lean=os.environ.get('LEAN_BIN','lean')
B='3e405c318cab255d489c39f8c11a07b8232dd5b7'
env=os.environ|{'LEAN_PATH':os.pathsep.join([str(out),os.environ['MATHLIB_SEARCH_PATH']])}
def run(*argv,**kw):return subprocess.run(argv,check=True,**kw)
def git(*argv):return subprocess.check_output(['git','-C',repo,*argv])
assert 'version 4.36.0' in subprocess.check_output([lean,'--version'],text=True)
local={p.stem:p for p in [*here.glob('*.lean'),*(here/'sources').glob('*.lean'),*(here/'sources/B11').glob('*.lean')]}
seen=set()
def build(n):
 if n in seen:return
 f=Path(*n.split('.')).with_suffix('.lean')
 data=local[n].read_bytes() if n in local else git('show',B+':'+('formal_lab/' if n.startswith('ChanLab.') else 'formal_math/')+str(f))
 for dep in re.findall(r'^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)',data.decode(),re.M):
  if dep in local or dep.startswith(('Chan.','ChanDyn.','ChanLab.')):build(dep)
 dest=out/f;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
 flags=['-DwarningAsError=true'] if n in ('Clock','SignalChecks','BookCheck','Consumer') else []
 print(n,flush=True)
 run(lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false',*flags,'-R',out,'-o',f.with_suffix('.olean'),f,cwd=out,env=env)
 seen.add(n)
for n in sys.argv[1:] or ['Clock']:build(n)
