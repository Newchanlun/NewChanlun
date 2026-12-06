import Lean
open Lean
def main (args : List String) : IO UInt32 := do
  let old :: newRoot :: mods := args | return 3
  initSearchPath (← findSysroot)
  let common ← searchPathRef.get
  let names := mods.toArray.map String.toName
  let inputs := names.map fun m => ({module := m} : Import)
  searchPathRef.set (System.FilePath.mk old :: common)
  let a := (← importModules inputs {} (level := .private)).setExporting false
  searchPathRef.set (System.FilePath.mk newRoot :: common)
  let b := (← importModules (inputs ++ #[{module := `Chan.Proofs.RealEndpoints},{module := `ChanTest.Fm2500RealEndpoints}]) {} (level := .private)).setExporting false
  let some (.ctorInfo mkA) := a.find? `Chan.Defs.Alt.Seg.mk | return 4
  let some (.ctorInfo mkB) := b.find? `Chan.Defs.Alt.Seg.mk | return 5
  unless mkA.numFields == 3 && mkB.numFields == 7 do return 6
  let mut same := 0
  let mut ndry := 0
  for (n,ci) in a.constants.toList do
    let some idx := a.getModuleIdxFor? n | continue
    let m := a.header.moduleNames[idx.toNat]!
    unless names.contains m do continue
    let .thmInfo v := ci | continue
    let some (.thmInfo w) := b.find? n | continue
    if v.value == w.value then same := same+1 else
      IO.println s!"变化 {m} {n}"
      ndry := ndry+1
  IO.println s!"同名旧定理 已比对 {same+ndry} 直接证明项相同 {same} 变化 {ndry}"
  return 0
