import sys,os,re,subprocess
from pathlib import Path
D=Path(__file__).resolve().parent
S=D/'formal_math'; O=D/'build'; O.mkdir(exist_ok=True)
K=Path('/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages')
env=os.environ|{'LEAN_PATH':':'.join(map(str,[O,*K.glob('*/.lake/build/lib/lean')])), 'ELAN_TOOLCHAIN':(S/'lean-toolchain').read_text().strip()}
def build(p,mod=None):
 for m in re.findall(r'^(?:public |private )?import (Chan(?:\.\w+)+)',p.read_text(),re.M):
  f=Path(*m.split('.')); out=(O/f).with_suffix('.olean')
  if not out.exists():
   out.parent.mkdir(parents=True,exist_ok=True);build((S/f).with_suffix('.lean'),out)
 args=['lean','-DautoImplicit=false','-DwarningAsError=true']
 if mod:args+=['-o',str(mod)]
 subprocess.run([*args,str(p)],env=env,cwd=S if mod else D,check=True)
build(Path(sys.argv[1]).resolve())
