from pathlib import Path
import subprocess as s,os,re,sys
root=Path(__file__).resolve().parents[1]; fm=root/'work/formal_math'; out=root/'work/olean'
pkg=Path('/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages')
env=os.environ|{'LEAN_PATH':':'.join(map(str,[out,*sorted(pkg.glob('*/.lake/build/lib/lean'))]))}
def run(args):return s.run(args,cwd=fm,env=env)
def build(n):
 p=fm/(n.replace('.','/')+'.lean'); o=out/(n.replace('.','/')+'.olean')
 if o.exists():return
 for m in re.findall(r'^(?:(?:public|meta|private) )*import (Chan[\w.]*)',p.read_text(),re.M):build(m)
 o.parent.mkdir(exist_ok=True,parents=True); print(n,flush=True)
 r=run(['lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',str(o),str(p)])
 if r.returncode:sys.exit(r.returncode)
if __name__=='__main__':
 if sys.argv[1]=='probe':sys.exit(run(['lean',str(root/'evidence'/sys.argv[2])]).returncode)
 for n in sys.argv[1:]:build(n)
