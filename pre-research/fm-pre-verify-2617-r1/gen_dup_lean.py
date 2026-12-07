from gen import *
ls=['import Lean']+['import '+ns(f) for f in files]+['open Lean Meta Elab Command']
names=[ns(f)+'.'+n for f in files for priv,k,n,b in decls(f.read_text()) if not priv and k=='theorem']
ls+=['def targets : List Name := ['+', '.join(chr(96)+n for n in names)+']']
ls+=['def newMods : List Name := ['+', '.join(chr(96)+ns(f) for f in files)+']']
ls+=['''run_cmd liftTermElabM do
  let env ← getEnv
  let list := env.constants.toList.filter fun (n, ci) =>
    (n.getRoot.toString.startsWith "Chan") && ci matches .thmInfo _ 
  let ts ← targets.mapM getConstInfo
  let mut count : Nat := 0
  for (name, c) in list do
    if newMods.any (·.isPrefixOf name) then continue
    count := count+1
    for t in ts do
      if c.levelParams.length == t.levelParams.length then
        let q := c.instantiateTypeLevelParams (t.levelParams.map Level.param)
        if q == t.type then logInfo m!"同型 {t.name} {c.name}"
  logInfo m!"已导入的主干定理及自动生成常量 {count}"''']
(D/'DuplicateTypes.lean').write_text('\n'.join(ls))

