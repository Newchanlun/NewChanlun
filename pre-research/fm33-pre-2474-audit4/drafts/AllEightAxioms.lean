import Lean
import ChanTest.Step4Enum
import ChanExplore.RawValid
import ChanExplore.D3RawValid
import ChanExplore.ComboGate
import ChanExplore.ComboGateWellFormed
import ChanExplore.ComboGateStable
import ChanTest.Step4Table26
import ChanTest.Step4Witnesses

open Lean

/-!
# 第四步全覆盖公理检查脚本（含全部公开与私有定理）

通过 `Environment` 遍历本次第四步全部 7 个新增模块中的所有 `thmInfo`（包含 `_private.*`），
调用 `Lean.collectAxioms` 核查每条定理的公理集合仅含标准公理
`[propext, Classical.choice, Quot.sound]` 之子集，严禁 `sorryAx`、`Lean.ofReduceBool`
（`native_decide`）或任何非标准公理。
-/

def targetModules : List Name := [
  `ChanExplore.RawValid,
  `ChanExplore.D3RawValid,
  `ChanExplore.ComboGate,
  `ChanExplore.ComboGateWellFormed,
  `ChanExplore.ComboGateStable,
  `ChanTest.Step4Table26,
  `ChanTest.Step4Witnesses,
  `ChanTest.Step4Enum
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
