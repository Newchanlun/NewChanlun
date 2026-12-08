module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.CleanSplit
public import Chan.Defs.Path.History
public import Chan.Proofs.CanonicalTowerHistory

/-!
# #2630 B-28：前缀确定读数与延拓候选
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm84Pending

open Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path

def initial : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0]
def base (h : List Nat) : AltSeq Nat :=
  ((klineOverlapBase (P := Nat) ⟨.up⟩).build (h.map fun p => ⟨p,p,le_rfl⟩)).seq
def steps (h : List Nat) : List (Seg Nat) := (base h).items
def cutConfirmed (h : List Nat) : Bool := cleanSplitRule.confirmed 0 (steps h) [] 0 3

/-- B-28：同一八段前缀在平价追加时不确认切点 3，向上追加时确认且占优；
前缀上即有确定的读数，也可在两个明确给定的延拓里重算出两种候选。 -/
theorem twoExtensionReads :
    (steps initial).length = 8 ∧
    cutConfirmed initial = false ∧
    cutConfirmed (initial ++ [0]) = false ∧
    cutConfirmed (initial ++ [1]) = true ∧
    cleanSplitRule.preferred 0 (steps (initial ++ [1])) [] 0 3 = true ∧
    sampleCandidatesOn (fun _ => true) cutConfirmed initial [[0], [1]] = [false, true] :=
  by decide +kernel

/-- B-28：对是否确认指定块尾这一布尔读数，延拓可达的精确像就是假、真两项。 -/
abbrev exactExtensionImage : PendingCandidates cutConfirmed initial (fun _ => True) where
  values := [false, true]
  unique := by decide +kernel
  exactImage b := by
    cases b
    · exact ⟨fun _ => ⟨[0], trivial, by decide +kernel⟩, fun _ => by decide +kernel⟩
    · exact ⟨fun _ => ⟨[1], trivial, by decide +kernel⟩, fun _ => by decide +kernel⟩

/-- B-28：同一前缀的布尔读数不满足主干全延拓不变性。 -/
theorem currentReadNotConfirmed : ¬ Confirmed cutConfirmed initial := by
  intro stable
  exact (by decide +kernel : cutConfirmed (initial ++ [1]) ≠ cutConfirmed initial) (stable [1])

def finishedBase := base (initial ++ [1])
def finishedRow : CutChain finishedBase.items.length :=
  ⟨[0,3,6,9], by decide +kernel, by decide +kernel, by decide +kernel⟩
def finishedTower : LevelTower cleanSplitRule .firstSegment finishedBase :=
  Chan.Proofs.CanonicalTower.History.mkOneRowTower cleanSplitRule .firstSegment finishedBase
    finishedRow (by decide +kernel) (by decide +kernel)

/-- B-28：向上延拓给出合法局部规范塔，切点 [0,3,6,9]；段表由同一价格读取器提取。 -/
theorem completedCanonical :
    ValidDecomp finishedTower = true ∧ IsLocalCanonical finishedTower = true ∧
    finishedTower.cuts = [[0,3,6,9]] := by decide +kernel

end Chan.Audit.Separation.Fm84Pending
