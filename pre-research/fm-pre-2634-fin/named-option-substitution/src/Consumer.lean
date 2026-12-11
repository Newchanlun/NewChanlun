import Named.Capacity
import Mathlib.Tactic.FinCases

/-! 下游从定理接口判别原树根节点；独立入口，不是非作者验收。 -/
namespace Consumer
set_option maxRecDepth 10000
open Named ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.GreeksTwoRows
def pair (x y : Nat) (i : Fin 2) : Nat := if i=0 then x else y
def two (x y : Nat) (b c : ℝ) (i : Fin 2) : Account :=
  ⟨if i=0 then b else c,pair x y i⟩
def one (q : Nat) (b : ℝ) (_ : Fin 1) : Account := ⟨b,q⟩
def full : Flow := ⟨200,4,2⟩
def thin : Flow := ⟨200,4,1⟩
def rows (x y : Nat) (d : Flow) := (allocation? (pair x y) d).map List.ofFn

theorem readRows : rows 100 100 full = some [⟨100,2,1⟩,⟨100,2,1⟩] ∧
    rows 50 150 full = none ∧ rows 100 100 thin = none := by decide +kernel

theorem splitLots : Joint .covered 0 (one 200 0) full ∧
    ¬Joint .covered 0 (two 50 150 0 0) full ∧ Joint .covered 0 (two 100 100 0 0) full := by
  have nonneg (x y) (i : Fin 2) : 0 ≤ (two x y 0 0 i).cash := by simp [two]
  refine ⟨(allocation_iff _ _ _ (fun _ => le_refl _)).mp ?_,?_,
    (allocation_iff _ _ _ (nonneg 100 100)).mp ?_⟩
  · change (allocation? (fun _ : Fin 1 => 200) full).isSome = true
    decide +kernel
  · intro h
    have e := (allocation_iff _ _ _ (nonneg 50 150)).mpr h
    exact (by decide +kernel : ¬ (allocation? (pair 50 150) full).isSome = true) e
  · change (allocation? (pair 100 100) full).isSome = true
    decide +kernel

theorem depth : Joint .covered 0 (one 100 0) thin ∧ ¬ Joint .covered 0 (two 100 100 0 0) thin := by
  constructor
  · apply (allocation_iff _ _ _ (fun _ => le_refl _)).mp
    change (allocation? (fun _ : Fin 1 => 100) thin).isSome = true
    decide +kernel
  · intro h
    have e := (allocation_iff _ _ _ (fun i => by simp [two])).mpr h
    exact (by decide +kernel : ¬ (allocation? (pair 100 100) thin).isSome = true) e

theorem rootPx : spot 0=1000 ∧ highPx 0 = lift 505 ∧ lowPx 0 = (1000+lift 505)/2 := by
  have s : spot 0 = 1000 := by norm_num [spot,stock,value,seen,stockR,stockQ]
  have h : highPx 0 = actual 0 := sameContract _ _
  rw [codeToPrice] at h
  change highPx 0 = lift (codeQ 0:ℝ) at h
  norm_num [codeQ,stockQ,tauQ] at h
  exact ⟨s,h,by linarith [(prices 0).2.2.2.2]⟩

theorem highBound : 0 < highPx 0 ∧ highPx 0 ≤ 806 := by
  have h : highPx 0 = actual 0 := sameContract _ _
  exact ⟨(prices 0).1,h ▸ (pathCap 0).2.2⟩

/-- 同资本、同两本 100 股、同报价盘口：只改现金归属或结算制度。 -/
theorem privateCash :
    Joint .prepay 0 (two 100 100 80600 80600) full ∧
    ¬ Joint .prepay 0 (two 100 100 0 161200) full ∧
    Joint .covered 0 (two 100 100 0 161200) full ∧
    Joint .prepay 0 (one 200 161200) full := by
  have pos := highBound.1
  have hi := highBound.2
  refine ⟨(joint_iff ..).mpr ⟨?_,by decide +kernel⟩,?_,?_,(joint_iff ..).mpr ⟨?_,by decide +kernel⟩⟩
  · intro i
    simp [two,pair,cashTest]
    linarith
  · intro h
    have k := ((joint_iff ..).mp h).1 0
    have e := k.2.2 rfl
    norm_num [two,pair] at e
    linarith
  · apply (allocation_iff _ _ _ (fun i => by simp [two]; split <;> norm_num)).mp
    change (allocation? (pair 100 100) full).isSome = true
    decide +kernel
  · intro i
    norm_num [one,cashTest]
    linarith

/-- 100 股、零现金。卖股→买一张→卖开一张→再买一张：在原价上逐腿读本账现金。 -/
theorem balances :
    let a : Account := ⟨0,100⟩
    balance 0 a ⟨100,0,0⟩ = 100000 ∧
    balance 0 a ⟨100,1,0⟩ = 100000 - 100*lowPx 0 ∧
    balance 0 a ⟨100,1,1⟩ = 100*lowPx 0 ∧
    balance 0 a ⟨100,2,1⟩ = 0 := by
  have e := (prices 0).2.2.2.2
  rw [rootPx.1] at e
  simp [balance,rootPx.1]
  exact ⟨by norm_num,by linarith only [e],by linarith only [e]⟩

theorem noLongOnly (t : Pre) (c x y b q : ℝ) (hq : 0<q) (hy : 0≤y) :
    ¬ Tracks t (optionBook c x y) (shareBook b q) := by
  intro h
  have e := ((identify ..).mp h).2.2
  linarith
#eval rows 100 100 full
#eval rows 50 150 full
#eval rows 100 100 thin
#print axioms Named.identify
#print axioms Named.noLaterRescue
#print axioms Named.escrowCovers
#print axioms Named.prices
#print axioms Named.valid
#print axioms Named.prepaid
#print axioms Named.makeFills
#print axioms Named.sameCapital
#print axioms Named.exactFlow
#print axioms Named.local_iff
#print axioms Named.joint_iff
#print axioms Named.allocation_iff
#print axioms readRows
#print axioms splitLots
#print axioms depth
#print axioms rootPx
#print axioms privateCash
#print axioms balances
#print axioms noLongOnly
end Consumer
