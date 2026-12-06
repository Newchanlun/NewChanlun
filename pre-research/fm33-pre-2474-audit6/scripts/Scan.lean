import Lean
import ChanTest.Step6Verify
open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let targets := #[`ChanExplore.SegLandBase,`ChanExplore.SegLand,`ChanExplore.SegLandMain,`ChanExplore.SegLandRelations,`ChanExplore.SegLandPatchEquiv,`ChanTest.Step6Verify]
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "模块缺失"
    let mut count := 0
    let mut priv := 0
    for (n, ci) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx && ci matches .thmInfo _ then
        let ax ← collectAxioms n
        IO.println s!"{mod} {n} {ax}"
        unless ax.all (fun a => #[``propext,``Quot.sound,``Classical.choice].contains a) do
          throwError "越界公理 {n}"
        count := count + 1
        if n.isInternal || n.toString.startsWith "_private." then priv := priv+1
    IO.println s!"合计 {mod} {count} 内部名 {priv}"
    if count == 0 then throwError "空模块"
