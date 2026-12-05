import ChanExplore.ExistenceSummary
import Lean
open Lean
run_elab do
  let env ← getEnv
  let ms := [`ChanExplore.Greedy,`ChanExplore.Rules,`ChanExplore.TopZero,`ChanExplore.InterfaceLaws,
    `ChanExplore.LowerBound,`ChanExplore.ExistenceSummary]
  let ours := env.constants.fold (init := #[]) fun a n ci => Id.run do
    let some i := env.getModuleIdxFor? n | return a
    let m := env.allImportedModuleNames[i.toNat]!
    if ms.contains m then return a.push (m,n,ci) else return a
  for (m,n,ci) in ours do
    if ci matches .thmInfo _ then
      let axs ← collectAxioms n
      logInfo m!"公理 {m} {n} {axs}"
  let objs := [`Chan.Defs.Limits.CanonicalUniqueSpec,`Chan.Defs.Level.IsLocalCanonical,
    `Chan.Defs.Level.InterfaceLaws,`Chan.Defs.Level.carryNineRule,`Chan.Defs.Level.noCapRule,
    `Chan.Defs.Level.sameLevelRule,`Chan.Defs.Level.LocalCanonicalDecomp]
  for obj in objs do
    let some i := env.getModuleIdxFor? obj | throwError "缺声明 {obj}"
    let direct := ours.filter fun (_,_,ci) => ci.getUsedConstantsAsSet.contains obj
    logInfo m!"溯源 {obj} {env.allImportedModuleNames[i.toNat]!} {direct.size} 直接引用"
