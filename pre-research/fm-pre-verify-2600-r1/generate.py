from pathlib import Path
import re, subprocess
r=Path("/Volumes/AgentStorage/fm/work/verify-2600-r1")
base="cf482eae3b411769f6e7de4813453fdbf59e94ec"
modules=[p.removeprefix("formal_math/")[:-5].replace("/",".") for p in subprocess.check_output(["git","-C",r,"ls-tree","-r","--name-only",base,"formal_math"]).decode().splitlines() if re.match(r'^formal_math/Chan[/A-Za-z].*\.lean$|^formal_math/Chan\.lean$',p)]
assert len(modules)==127
fr=Path("pack/w3-stmts")
names=list(fr.glob("Fm1[2345]*.lean"))
checks=["import Lean","import Mathlib.Data.Finset.Sort"]
refs=[]
look=[]
for f in sorted(names):
    s=f.read_text()
    ns=re.search(r"^namespace (\S+)",s,re.M)[1]
    checks.append("import "+ns)
    s=re.sub(r"/-.*?-/","",s,flags=re.S)
    s=re.sub(r"^(module|public import [^\n]*|(?:@\[expose\] )?public section)\s*\n","",s,flags=re.M)
    s=s.replace("@[expose] def","def")
    for tag,n in re.findall(r"^(theorem|def|abbrev) (\S+)",s,re.M):
        refs.append((ns,n,tag))
    s=re.sub(r"^theorem (\S+)",r"axiom VerifyFrozen_\1",s,flags=re.M)
    s=re.sub(r":= by\s+sorry\b","",s)
    s=re.sub(r"^(def|abbrev) (\S+)",r"\1 VerifyFrozen_\2",s,flags=re.M)
    look.append(s)
checks+=["","open Lean Meta","",*look]
checks.append("""
def verifyFrozen (actual expected : Name) (body : Bool) : MetaM Unit := do
  let a ← getConstInfo actual
  let b ← getConstInfo expected
  unless a.levelParams.length == b.levelParams.length do
    throwError "宇宙参数数不同 {actual}"
  let us := a.levelParams.map mkLevelParam
  let same (x y : Expr) := withTransparency .all <| isDefEq x (y.instantiateLevelParams b.levelParams us)
  unless ← same a.type b.type do throwError "类型不同 {actual}"
  if body then
    let some x := a.value? | throwError "没有入库定义体 {actual}"
    let some y := b.value? | throwError "没有冻结定义体 {expected}"
    unless ← same x y do throwError "定义体不同 {actual}"
  logInfo m!"核同 {actual}"
""")
for ns,n,tag in refs:
    checks.append("run_meta verifyFrozen "+chr(96)+f"{ns}.{n} "+chr(96)+f"{ns}.VerifyFrozen_{n} "+("false" if tag=="theorem" else "true"))
    if tag=="theorem":
        checks.append("#print axioms "+ns+"."+n)
Path("FrozenCompare.lean").write_text("\n".join(checks)+"\n")
code=["import Lean"]+["import "+m for m in modules]+["import "+x.split(" ",1)[1] for x in checks[2:7]]
code.append("open Lean Meta\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192")
code.append("def addedNames : List Name := ["+",\n".join(chr(96)+ns+"."+n for ns,n,t in refs if t=="theorem")+"]")
code.append("def baseMods : List Name := ["+", ".join(chr(96)+m for m in modules)+"]")
code.append("""
run_meta do
  let e ← getEnv
  let mut olds : Array ConstantInfo := #[]
  for (n, v) in e.constants.toList do
    if isPrivateName n || n.isInternal then continue
    let some idx := e.getModuleIdxFor? n | continue
    if !(baseMods.contains e.header.moduleNames[idx]!) then continue
    if let .thmInfo _ := v then olds := olds.push v
  logInfo m!"基线模块 {baseMods.length} 公开定理常量 {olds.size} 候选 {addedNames.length}"
  for n in addedNames do
    let a ← getConstInfo n
    for b in olds do
      if a.levelParams.length != b.levelParams.length then continue
      let ok ← withoutModifyingState do
        let us ← b.levelParams.mapM fun _ => mkFreshLevelMVar
        withTransparency .all <| isDefEq a.type (b.type.instantiateLevelParams b.levelParams us)
      if ok then logInfo m!"同型 {n} : {b.name}"
  logInfo "比对结束"
""")
code+=["#check "+n for n in ["Chan.Proofs.InterfaceLaws.emb_lt_iff","Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps","Chan.Proofs.InterfaceLaws.mapBarEmb_hullInterval","Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList","Chan.Proofs.InterfaceLaws.relPos_mapEmb","Chan.Proofs.SegLand.hullInterval_extrema","Chan.Defs.Order.RelPos.Holds"]]
Path("BaselineCompare.lean").write_text("\n".join(code)+"\n")
print(len(refs), len(modules))

