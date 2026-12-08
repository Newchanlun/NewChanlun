from pathlib import Path
from graphlib import TopologicalSorter
import os,re,subprocess as sp,sys,concurrent.futures as cf
root=Path('/var/tmp/fm-pre-verify-2646-r2/repo/formal_math')
os.chdir(root)
pin=(root/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
tool=Path.home()/'.elan/toolchains'/pin/'bin'
out=root/'.lake/build/lib/lean'
out.mkdir(exist_ok=True,parents=True)
env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,[out,*sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))])))
opts=['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
if len(sys.argv)>1:
 sys.exit(sp.run([tool/'lean',*opts,sys.argv[1]],env=env).returncode)
for exe in ('lean','lake'): sp.run([tool/exe,'--version'],env=env,check=True)
stems='Fm80Decomp Fm82Lesson54 Fm82BottomThirdSell Fm82WeakSafety Fm83Return Fm83Nest Fm83NestLiteral Fm83Windows Fm85AuthorCases'.split()
modules=[str(next(Path('Chan/Audit').rglob(stem+'.lean')).with_suffix('')).replace('/','.') for stem in stems]
deps={}
def walk(n):
 if n in deps:return
 src=Path(n.replace('.','/')+'.lean')
 deps[n]=re.findall(r'^(?:(?:public|meta) )*import (Chan[\w.]*)\s*$',src.read_text(),re.M)
 for d in deps[n]:walk(d)
for n in modules:walk(n)
print(len(deps),'个项目模块，外部模块仅读已有产物',flush=True)
ts=TopologicalSorter(deps)
ts.prepare()
def build(n):
 src=Path(n.replace('.','/')+'.lean')
 dst=(out/src).with_suffix('.olean')
 dst.parent.mkdir(parents=True,exist_ok=True)
 sp.run([tool/'lean',*opts,'-o',dst,src],env=env,check=True)
 print(n,flush=True)
with cf.ThreadPoolExecutor(3) as pool:
 running={}
 while ts.is_active():
  for n in ts.get_ready():running[pool.submit(build,n)]=n
  finished,_=cf.wait(running,return_when=cf.FIRST_COMPLETED)
  for f in finished:f.result();ts.done(running.pop(f))
