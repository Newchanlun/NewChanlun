module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CleanSplitBase

/-!
# #2630 B-24：有合法分解不等于有唯一的局部规范分解

重述 #2322 W20/W21 的分离结构，改用四段整数价位；不依赖测试模块。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm84TiedCuts

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.CleanSplit

def rankAt {P : Type} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Option Nat :=
  if i = 0 ∧ (j = 3 ∨ j = 4) ∧ j ≤ xs.length ∧ CanSeedCenter xs 0 then some 1 else none

def tieRule : BlockRule.{0} where
  rank := fun _ xs _ i j => rankAt xs i j
  confirmed := fun _ _ _ _ _ => false

def extract : History Nat → AltSeq Nat := fun _ =>
  ⟨prices [0,2,0,2,0], by decide +kernel⟩

def row : CutChain (extract []).items.length :=
  ⟨[0,3], by decide +kernel, by decide +kernel, by decide +kernel⟩

def tower : LevelTower tieRule .firstSegment (extract []) :=
  Chan.Proofs.CanonicalTower.History.mkOneRowTower tieRule .firstSegment (extract []) row
    (by decide +kernel) (by decide +kernel)

/-- B-24：平局规则满足接口律；规则从不报告块已确认，因此没有据此承诺前缀稳定。 -/
theorem tieRuleInterfaceLaws : InterfaceLaws tieRule := by
  intro A B _ _ k xs ys f past i j
  unfold checkStageInterfaceLaws
  simp only [tieRule, rankAt, List.length_map, canSeedCenter_mapEmb, canSeedCenter_dual]
  by_cases h : i = 0 ∧ (j = 3 ∨ j = 4) ∧ j ≤ xs.length ∧ CanSeedCenter xs 0
  · obtain ⟨rfl,hj,hb,hc⟩ := h
    rcases hj with rfl | rfl <;> simp [hb,hc,List.range_succ]
  · simp [h]

/-- B-24：四段折线首块可在 3 合法收尾；合法首块尾 3 和 4 却并列占优。 -/
theorem tiedFirstCuts :
    ValidDecomp tower = true ∧ winners tieRule 0 (extract []).items [] 0 = [3,4] :=
  by decide +kernel

/-- B-24：这条四段行情在平局规则下可切合法首块，但不能交出局部规范首块。 -/
theorem existsWithoutCanonicalUnique :
    DecompExistsSpec tieRule .firstSegment extract ∧
    ¬ CanonicalUniqueSpec tieRule .firstSegment extract := by
  constructor
  · intro _
    refine ⟨tower, tiedFirstCuts.1, fun _ => ⟨3, [], rfl, ?_⟩⟩
    change (tieRule.rank 0 (extract []).items [] 0 3).isSome = true
    decide +kernel
  · intro spec
    obtain ⟨a,_⟩ := spec tieRuleInterfaceLaws []
    have run := run_of_localCanonical a.val a.property.2
    generalize heq : a.val.cuts = rows at run
    cases run with
    | top h => exact (by decide +kernel : tieRule.ends 0 (extract []).items [] 0 ≠ []) h
    | next _ det _ =>
      obtain ⟨_,_,walk⟩ := blocks_walk tieRule 0 (extract []).items det
      cases walk with
      | stop h => exact (by decide +kernel : tieRule.ends 0 (extract []).items [] 0 ≠ []) h
      | step h _ => rw [tiedFirstCuts.2] at h; simp at h

end Chan.Audit.Separation.Fm84TiedCuts
