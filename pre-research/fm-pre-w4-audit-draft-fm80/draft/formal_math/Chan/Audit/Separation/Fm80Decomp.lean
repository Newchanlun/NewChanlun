module

public import Chan.Defs.Signal.Points
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Base.Instance

/-! # FM-80：一条折线的两种合法分解与同一原始切点 -/

@[expose] public section

namespace Chan.Audit.Separation.Fm80Decomp

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Defs.Signal

def basePrices : List Int := [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 0, 20, 0, 5, 0, 5]
def base : AltSeq Int :=
  ((klineOverlapBase (P := Int) ⟨.up⟩).build (basePrices.map fun p => ⟨p, p, le_rfl⟩)).seq

def rule : BlockRule.{0} := carryNineRule { CarryNineParams.default with timing := .seeded }

def splitRow : CutChain base.items.length := ⟨[0, 3, 6, 9, 12, 15], by decide, by decide, by decide⟩
def mergedRow : CutChain base.items.length := ⟨[0, 9, 12, 15], by decide, by decide, by decide⟩

def splitTower : LevelTower rule .firstSegment base :=
  ⟨⟨[splitRow], by decide⟩, by decide, by decide⟩

def mergedTower : LevelTower rule .firstSegment base :=
  ⟨⟨[mergedRow], by decide⟩, by decide, by decide⟩

/-- 给本见证的塔顶待分尾部登记首个最大延伸枢。段端点和核均从待分段表读出。 -/
def topCenter (xs : List (Seg Int)) : List (Center Int) :=
  (do
    let s ← firstSeedFrom xs 0
    Center.window? xs s (s + extRun xs s)).toList

def certifyTop (xs : List (Seg Int)) (marks : List Nat) : Option (StageLedger rule 1 xs marks) :=
  if hm : marks = [0] then
    let cs := topCenter xs
    if hc : cs.Pairwise (fun a b => a.stop ≤ b.start) then
      if ha : ∀ z ∈ cs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover then
        some (hm.symm ▸
          { validMarks := by simp
            price := fun i => DirectedEndpoints.fromSeg xs[i.val]
            legal := by simp
            completed := []
            aligned := rfl
            centers := cs
            chronological := hc
            actual := ha
            respectsCuts := by simp
            accounts := by simp
            origin := 0
            originBounded := Nat.zero_le _ } : StageLedger rule 1 xs marks)
      else none
    else none
  else none

def sellAtRaw (t : LevelTower rule .firstSegment base) (raw : Nat) : Option Bool := do
  let (_, stage) ← t.stages?
  let cut ← stage.raw.idxOf? raw
  match Decomposition.ofTowerStage? t 1 certifyTop with
  | some d => some (isThirdSell d cut)
  | none => none

/-- B-4：同一十五段折线用同一块语言，两座塔都合法。原始切点 15 在两塔的层内
下标各为 5、3；拆分首九段时是三卖，合并首九段时不是。给定这套规则，只有合并一侧通过局部规范检查。 -/
theorem sameRawThirdSellSeparates :
    ValidDecomp splitTower = true ∧ ValidDecomp mergedTower = true ∧
    splitTower.cuts ≠ mergedTower.cuts ∧
    IsLocalCanonical splitTower = false ∧ IsLocalCanonical mergedTower = true ∧
    sellAtRaw splitTower 15 = some true ∧ sellAtRaw mergedTower 15 = some false := by
  decide +kernel

end Chan.Audit.Separation.Fm80Decomp
