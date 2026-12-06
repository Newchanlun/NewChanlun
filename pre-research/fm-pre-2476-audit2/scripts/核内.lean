import ChanExplore.CleanSplit2476.AuditAllAxioms
import Lean
open Lean
run_elab do
  let env ← getEnv
  let mut seen : Nat := 0
  let mut th : Nat := 0
  for (n,c) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[idx.toNat]!
    unless m.toString.startsWith "ChanExplore.CleanSplit2476." do continue
    seen := seen+1
    if c.isUnsafe then logInfo m!"生成的不安全常量 {m} {n}"
    if c matches .axiomInfo _ then throwError m!"本地公理 {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless [`propext,`Classical.choice,`Quot.sound].contains a do throwError m!"额外公理 {n} {a}"
    if c matches .thmInfo _ then
      th := th+1
      logInfo m!"定理 {m} {n} {ax.toList}"
  logInfo m!"完成 常量 {seen} 定理 {th}"
