from pathlib import Path
import os,re,subprocess,sys
out=Path("../..").resolve()/"oleans"
out.mkdir(exist_ok=True)
packages=Path(".lake/packages")
ext=sorted(x.resolve() for x in packages.glob("*/.lake/build/lib/lean") if x.is_dir())
mathlib=packages.resolve()/"mathlib/.lake/build/lib/lean"
assert mathlib in ext
os.environ["LEAN_PATH"]=os.pathsep.join(map(str,[out,*ext]))
done=set()
def build(mod):
 if mod in done: return
 name=Path(*mod.split(".")); f=name.with_suffix(".lean")
 assert mod.split(".")[0] in {"Chan","ChanTest"},mod
 for line in f.read_text().splitlines():
  m=re.match(r"^(?:(?:public|meta|all|private) +)*import +((?:Chan|ChanTest)\.[A-Za-z0-9_.]+)",line)
  if m: build(m[1])
 dest=(out/name).with_suffix(".olean")
 dest.parent.mkdir(parents=True,exist_ok=True)
 if not dest.exists():
  print("编译",mod,flush=True);subprocess.run(["lean","-o",dest,f],check=True)
 done.add(mod)
for mod in ["Chan.Proofs.KlineBasics","Chan.Proofs.ProxyKernel","ChanTest.KlineBasicsWitnesses","ChanTest.CenterBasicsWitnesses","ChanTest.StructImpulseWitnesses"]: build(mod)
print("靶向模块闭包",len(done),flush=True)
if len(sys.argv)>1:subprocess.run(["lean",sys.argv[1]],check=True)

