import Lean
import ChanExplore.SegLandBase
import ChanExplore.SegLand
import ChanExplore.SegLandMain
import ChanExplore.SegLandRelations
import ChanExplore.SegLandPatchEquiv
import ChanTest.Step6Verify

open Lean

/-!
# 第六步全覆盖公理与宇宙参数核查脚本（含全部公开与私有定理）

遍历第六步全部 6 个新增模块在环境中的全部 `thmInfo`（含所有 `_private.*` 声明），
调用 `Lean.collectAxioms` 验证每条定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]` 之子集，
并打印每条定理的宇宙参数列表以核实宇宙多态性。
-/

def targetModules : List Name := [
  `ChanExplore.SegLandBase,
  `ChanExplore.SegLand,
  `ChanExplore.SegLandMain,
  `ChanExplore.SegLandRelations,
  `ChanExplore.SegLandPatchEquiv,
  `ChanTest.Step6Verify
]

def allowedAxioms : List Name := [
  `propext,
  `Classical.choice,
  `Quot.sound
]

def runAxiomAndUnivAudit : MetaM Unit := do
  let env ← getEnv
  let mut totalThms := 0
  let mut totalPriv := 0
  let mut totalPub := 0
  let mut badCount := 0
  for modName in targetModules do
    match env.getModuleIdx? modName with
    | none =>
      IO.println s!"ERROR: module {modName} not found in environment!"
      badCount := badCount + 1
    | some modIdx =>
      let modData := env.header.moduleData[modIdx.toNat]!
      let mut modThms : Array (Name × List Name) := #[]
      for declName in modData.constNames do
        if let some (.thmInfo info) := env.find? declName then
          modThms := modThms.push (declName, info.levelParams)
      IO.println s!"=== Module {modName} (theorems: {modThms.size}) ==="
      for (declName, lvls) in modThms do
        let axs ← Lean.collectAxioms declName
        let axList := axs.toList
        let isPriv := declName.toString.startsWith "_private."
        totalThms := totalThms + 1
        if isPriv then totalPriv := totalPriv + 1 else totalPub := totalPub + 1
        let bad := axList.filter fun a => !allowedAxioms.contains a
        if !bad.isEmpty then
          badCount := badCount + 1
          IO.println s!"  [FAIL] {declName} lvls={lvls} : {axList} (DISALLOWED: {bad})"
        else
          IO.println s!"  [OK] {declName} lvls={lvls} : {axList}"
  IO.println s!"=== SUMMARY: modules={targetModules.length} total_theorems={totalThms} (public={totalPub}, private={totalPriv}) bad={badCount} ==="
  if badCount > 0 then
    throwError s!"Axiom audit failed with {badCount} violations!"

#eval runAxiomAndUnivAudit
