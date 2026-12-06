import Lean
import ChanExplore.D3Stable
import ChanExplore.Step5Variants
import ChanExplore.SegMin
import ChanExplore.SegMinMain
import ChanExplore.SegMinAgree
import ChanTest.Step5Table26
import ChanTest.Step5MainCheck
import ChanTest.Step5CompareA

open Lean

/-!
# 第五步全覆盖公理核查脚本（含全部公开与私有定理）

遍历第五步全部 8 个新增模块（含自第四步独审纳入的 `ChanExplore.D3Stable`）在环境中的全部
`thmInfo`（含所有 `_private.*` 声明），调用 `Lean.collectAxioms` 验证每条定理仅依赖标准三公理
`[propext, Classical.choice, Quot.sound]` 之子集。
-/

def targetModules : List Name := [
  `ChanExplore.D3Stable,
  `ChanExplore.Step5Variants,
  `ChanExplore.SegMin,
  `ChanExplore.SegMinMain,
  `ChanExplore.SegMinAgree,
  `ChanTest.Step5Table26,
  `ChanTest.Step5MainCheck,
  `ChanTest.Step5CompareA
]

def allowedAxioms : List Name := [
  `propext,
  `Classical.choice,
  `Quot.sound
]

def runAxiomAudit : MetaM Unit := do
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
      let mut modThms : Array Name := #[]
      for declName in modData.constNames do
        if let some (.thmInfo _) := env.find? declName then
          modThms := modThms.push declName
      IO.println s!"=== Module {modName} (theorems: {modThms.size}) ==="
      for declName in modThms do
        let axs ← Lean.collectAxioms declName
        let axList := axs.toList
        let isPriv := declName.toString.startsWith "_private."
        totalThms := totalThms + 1
        if isPriv then totalPriv := totalPriv + 1 else totalPub := totalPub + 1
        let bad := axList.filter fun a => !allowedAxioms.contains a
        if !bad.isEmpty then
          badCount := badCount + 1
          IO.println s!"  [FAIL] {declName} : {axList} (DISALLOWED: {bad})"
        else
          IO.println s!"  [OK] {declName} : {axList}"
  IO.println s!"=== SUMMARY: modules={targetModules.length} total_theorems={totalThms} (public={totalPub}, private={totalPriv}) bad={badCount} ==="
  if badCount > 0 then
    throwError s!"Axiom audit failed with {badCount} violations!"

#eval runAxiomAudit
