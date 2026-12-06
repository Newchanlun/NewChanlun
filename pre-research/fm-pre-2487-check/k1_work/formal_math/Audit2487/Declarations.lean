import ChanExplore.Leading2487.UpperAndCleanSplit
import Lean
open Lean
run_elab do
  let e ← getEnv
  let mut t : Nat := 0
  let mut d : Nat := 0
  let mut u : Nat := 0
  for (n,c) in e.constants.toList do
    let some i := e.getModuleIdxFor? n | continue
    let mod := e.allImportedModuleNames[i.toNat]!
    unless mod.toString.startsWith "ChanExplore.Leading2487." do continue
    if c.isUnsafe then
      u := u + 1
      logInfo m!"自动非安全声明 {mod} {n}"
    if c.isTheorem || (c.isDefinition && !c.isUnsafe) then
      let axs ← collectAxioms n
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do throwError m!"{n} {ax}"
    match c with
    | .thmInfo _ => t := t + 1
    | .defnInfo _ => d := d + 1
    | .axiomInfo _ => throwError m!"新公理 {n}"
    | _ => pure ()
  logInfo m!"定理 {t} 定义项 {d} 非安全项 {u}"
