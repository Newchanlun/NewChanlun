import ast, re, subprocess
from pathlib import Path
bas="d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d"
def gg(*a):return subprocess.check_output(["git",*a]).decode()
fm=Path("formal_math")
def m(p):return p.relative_to(fm).with_suffix("").as_posix().replace("/",".")
paths=[Path(x) for x in gg("diff","--name-only",bas,"HEAD").splitlines()]
ro=["Chan","ChanTest","ChanDyn","ChanChallenge","ChanExplore"]
mm={m(p):p for r in ro for p in (fm/r).rglob("*.lean")}
mm.update({m(p):p for p in fm.glob("*.lean")})
base_paths=[p for p in mm.values() if p not in paths]
prior='\n'.join(p.read_text() for p in base_paths)
src=gg("show",bas+":formal_math/verification/runner/run.py")
ns={}
for n in ast.parse(src).body:
 if isinstance(n,ast.FunctionDef) and n.name in ("lane","allowed_edge") or isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id in ("FOUNDATION","PROOF_LANES","AUDIT_LANES","EXTERNAL") for t in n.targets):
  exec(compile(ast.Module(body=[n],type_ignores=[]),"<基线>","exec"),ns)
def imports(p):return re.findall(r"^(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)",p.read_text(),re.M)
for p in paths:
 mod=m(p)
 assert re.search(r"^namespace "+re.escape(mod)+r"$",p.read_text(),re.M)
 assert not re.search(r"\b"+p.stem+r"\b",prior),p
 seen=set()
 def walk(k):
  if k in seen:return
  seen.add(k)
  for t in imports(mm[k]):
   assert ns["allowed_edge"](mod,t,mm,k!=mod),(mod,t)
   if t in mm:walk(t)
 walk(mod)
 print(mod,"直接",",".join(imports(p)),"内容闭包",len(seen))
assert len(mm)==172
print("基线 153 份内容源码中不含这 19 个模块的独有命名空间末名。")

