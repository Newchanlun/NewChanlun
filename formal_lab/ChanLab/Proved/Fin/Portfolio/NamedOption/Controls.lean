module

public import ChanLab.Proved.Fin.Portfolio.NamedOption

/-! 在同一盘口只改分账、垫款顺序或一张供量。例子通过正式成交接口判断，可随库重建。 -/

namespace ChanLab.Fin.NamedOption.Controls

@[expose] public section

set_option maxRecDepth 10000
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.GreeksTwoRows
noncomputable section
attribute [local irreducible] highPx lowPx spot

def pair (x y : Nat) (i : Fin 2) : Nat := if i=0 then x else y
def two (x y : Nat) (b c : ℝ) (i : Fin 2) : Account :=
  ⟨if i=0 then b else c,pair x y i⟩
def one (q : Nat) (b : ℝ) (_ : Fin 1) : Account := ⟨b,q⟩
def full : Flow := ⟨200,4,2⟩

/-- 同样合计 200 股：合账、分作 100/100 均能实成；50/150 不能。 -/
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

def desk : Flow := ⟨300,6,3⟩
def cust (t : Pre) (i : Fin 2) : Account :=
  if i=0 then ⟨100*highPx t-1,100⟩ else ⟨200*highPx t+2,200⟩
def pool (t : Pre) (_ : Fin 1) : Account := ⟨300*highPx t+1,300⟩

/-- 先买齐时，合账多一元而甲差一元；允许同账担保错峰则两重均成交。 -/
theorem oneDollarBoundary (t : Pre) :
    Joint .prepay t (pool t) desk ∧ ¬ Joint .prepay t (cust t) desk ∧
    Joint .covered t (cust t) desk := by
  have floor : 100 ≤ highPx t := by
    have eq : highPx t = actual t.castSucc := by
      unfold highPx
      exact sameContract t.castSucc none
    rw [eq]
    linarith only [(pathCap t.castSucc).1, (marketBounds t.castSucc).1,
                   le_max_left (stockR t.castSucc - 900) (0:ℝ)]
  refine ⟨(joint_iff ..).mpr ⟨?_,?_⟩, ?_, (joint_iff ..).mpr ⟨?_,?_⟩⟩
  · intro i
    norm_num [pool,cashTest]; linarith
  · change Within (load (fun _ : Fin 1 => order 300)) desk
    decide +kernel
  · intro j
    have h := (((joint_iff ..).mp j).1 0).2.2 rfl
    norm_num [cust] at h
  · intro i
    by_cases h : i=0 <;> norm_num [cust,h,cashTest] <;> linarith
  · change Within (load (fun i : Fin 2 => order (if i=0 then 100 else 200))) desk
    decide +kernel

/-- 只减一张 450 供量：每重单独成交，放回同一盘口便不能都成交。 -/
theorem shortLow (t : Pre) :
    let d : Flow := ⟨300,5,3⟩
    Joint .covered t (fun _ : Fin 1 => cust t 0) d ∧
    Joint .covered t (fun _ : Fin 1 => cust t 1) d ∧ ¬ Joint .covered t (cust t) d := by
  dsimp only
  have cash (i : Fin 2) : 0 ≤ (cust t i).cash :=
    (((joint_iff ..).mp (oneDollarBoundary t).2.2).1 i).2.1
  rw [← allocation_iff _ _ _ (fun _ => cash 0), ← allocation_iff _ _ _ (fun _ => cash 1),
      ← allocation_iff _ _ _ cash]
  have shares (i : Fin 2) : (cust t i).shares = if i = 0 then 100 else 200 := by
    by_cases h : i = 0 <;> simp [cust, h]
  simp only [shares]
  decide +kernel

/-- 甲先卖股，买一张 450 并担保卖开一张 900：这是先买制度下的合法部分成交。
    这笔交易保持建仓时的估值，但在 6000 退出支留下严格较少的到期财富。 -/
theorem partialExit (t : Pre) :
    let a := cust t 0
    let f : Flow := ⟨100,1,1⟩
    Fill .prepay t a f ∧
    marked (endBook t a f) t.castSucc none = marked (shareBook a.cash a.shares) t.castSucc none ∧
    marked (endBook t a f) 81 (some (t,2)) = a.cash+100*lowPx t+45000 ∧
    marked (endBook t a f) 81 (some (t,2)) < marked (shareBook a.cash a.shares) 81 (some (t,2)) := by
  dsimp only
  have cash : 0 ≤ (cust t 0).cash := (((joint_iff ..).mp (oneDollarBoundary t).2.2).1 0).2.1
  have q : (cust t 0).shares = 100 := by simp [cust]
  have sold : Fill .prepay t (cust t 0) ⟨100,0,0⟩ := Fill.sell 100 (.start cash) (by simp [q])
  have buy : Fill .prepay t (cust t 0) ⟨100,1,0⟩ := by
    apply Fill.buy 1 sold (by simp)
    norm_num [balance]
    linarith only [cash,(prices t).2.2.2.1]
  have filled := Fill.write 1 buy (by decide)
  refine ⟨filled, sameCapital filled, ?_⟩
  have hseen := lastSeen (some (t,(2:Side)))
  have upper : spot t ≤ 1706 := by
    unfold spot
    change stockR t.castSucc ≤ 1706
    unfold stockR
    exact_mod_cast (allInputs.1 t.castSucc).2.1
  rw [frozenBook _ hseen, frozenBook _ hseen]
  norm_num [endBook,optionBook,shareBook,balance,q,finalAt,payout,legPay,qty,underlying,ChanLab.Tower.callIntrinsic]
  constructor <;> linarith only [(prices t).2.2.2.2,(prices t).2.2.2.1,upper]

end
end
end ChanLab.Fin.NamedOption.Controls
