module

public import ChanLab.Proved.Fin.Pricing.CallReplication.Market
import Mathlib.Tactic.FinCases

/-! # 有限个正行权价多头的逐支误差

`fundedSeparation` 给出固定菜单的严格正下界。菜单可空，现金可任取；两账只需把
当前的正股敞口与替代组合持过下一步，以后仍可自融资调仓。
`tierMissEvent` 在父市场的实际历史条件概率下度量到期错配事件。
来源：#2634 独审 7603784807 的 Consumer（固定菜单、错配事件）和 CallReplication.Tiers。
-/

namespace ChanLab.Fin.CallReplication

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows ChanLab.Tower

@[expose] public section
noncomputable section

set_option maxRecDepth 10000

theorem atZero (gs:List Leg):payout gs 0=0:=by
 induction gs with
 | nil=>rfl
 | cons g gs ih=>simp [payout,legPay,callIntrinsic,ih,g.strikePos.le]

/-- 有限菜单有自己的正下限。空菜单也允许。 -/
def floorK : List Leg → ℝ
  | [] => 900
  | g :: gs => min g.strike (floorK gs)

theorem floorFacts (gs : List Leg) :
    0 < floorK gs ∧ floorK gs ≤ 900 ∧ ∀ g ∈ gs, floorK gs ≤ g.strike := by
  induction gs with
  | nil => norm_num [floorK]
  | cons g gs ih =>
    refine ⟨lt_min g.strikePos ih.1, le_trans (min_le_right ..) ih.2.1, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · exact min_le_left ..
    · exact le_trans (min_le_right ..) (ih.2.2 _ h)

/-- 同一不等式允许任意张数、任意正乘数、任意有限个执行价；不是选一份合约试算。 -/
theorem spreadCone (d : ℝ) (hd : d ≤ 900) (gs : List Leg) (p : Pure gs)
    (hf : ∀g ∈ gs, d ≤ g.strike) :
    (6000-d)*payout gs 900 ≤ (900-d)*payout gs 6000 := by
  induction gs with
  | nil => simp [payout]
  | cons g gs ih =>
    have a := ih (fun l hl => p l (.tail _ hl)) (fun l hl => hf l (.tail _ hl))
    have q := mul_nonneg (p g (.head _)) g.multiplierPos.le
    change 0 ≤ qty g at q
    have k := hf g (.head _)
    have one : (6000-d)*callIntrinsic g.strike 900 ≤ (900-d)*callIntrinsic g.strike 6000 := by
      by_cases h : g.strike < 900
      · rw [callIntrinsic,callIntrinsic,max_eq_left (by linarith),max_eq_left (by linarith)]
        nlinarith
      · rw [callIntrinsic,max_eq_right (by linarith),mul_zero]
        exact mul_nonneg (by linarith) (le_max_right _ _)
    have leg := mul_le_mul_of_nonneg_left one q
    simp only [payout,legPay]
    linarith only [show (6000-d)*(qty g*callIntrinsic g.strike 900) ≤
         (900-d)*(qty g*callIntrinsic g.strike 6000) by convert leg using 1 <;> ring, a]

/-- 若三支财富误差都不超过 e，则 e 必须满足下列菜单不等式。 -/
theorem threeErrors (gs : List Leg) (p : Pure gs) (A B Q e d : ℝ)
    (hd : d ≤ 900) (hf : ∀g ∈ gs, d ≤ g.strike)
    (H : ∀z:Side, |A+payout gs (underlying z)-(B+Q*underlying z)| ≤ e) :
    5100*d*Q ≤ (12000-2*d)*e := by
  have E0 := (abs_le.mp (H 0)).2
  have E9 := (abs_le.mp (H 1)).1
  have E6 := (abs_le.mp (H 2)).2
  change A+payout gs 0-(B+Q*0)≤e at E0
  change -e≤A+payout gs 900-(B+Q*900) at E9
  change A+payout gs 6000-(B+Q*6000)≤e at E6
  rw [atZero] at E0
  have h9 := mul_le_mul_of_nonneg_left E9 (show 0≤6000-d by linarith)
  have h6 := mul_le_mul_of_nonneg_left E6 (show 0≤900-d by linarith)
  nlinarith only [E0,h9,h6,spreadCone d hd gs p hf]

/-- 未离轨时，固定正行权价菜单的到期误差在某个正概率退出支上达到严格正下界。 -/
theorem fundedSeparation {W T : Time → Leaf → ℝ} (sw : CanTrade W) (st : CanTrade T)
    (t : Pre) (B Q : ℝ) (hQ : 0<Q) (target : Funds T t none ⟨B,Q,[]⟩)
    (b : Book) (hb : Funds W t none b) (hz : b.shares=0) (p : Pure b.calls) :
    ∃z:Side, 0<residual t z ∧ 0<5100*floorK b.calls*Q/(12000-2*floorK b.calls) ∧
      5100*floorK b.calls*Q/(12000-2*floorK b.calls) ≤
         |W 81 (some (t,z))-T 81 (some (t,z))| := by
  let d := floorK b.calls
  obtain ⟨hd,hd9,hf⟩ := floorFacts b.calls
  let err := fun z:Side => |W 81 (some (t,z))-T 81 (some (t,z))|
  let e := max (err 0) (max (err 1) (err 2))
  have all : ∀ z:Side, err z≤e := by
    intro z; fin_cases z
    · exact le_max_left ..
    · exact le_trans (le_max_left ..) (le_max_right ..)
    · exact le_trans (le_max_right ..) (le_max_right ..)
  have attain : ∃z, err z=e := by
    by_cases a : err 0 ≥ max (err 1) (err 2)
    · exact ⟨0,(max_eq_left a).symm⟩
    · dsimp only [e]; rw [max_eq_right (le_of_not_ge a)]
      by_cases c : err 1 ≥ err 2
      · exact ⟨1,(max_eq_left c).symm⟩
      · exact ⟨2,(max_eq_right (le_of_not_ge c)).symm⟩
  have he (z:Side) : |b.cash+payout b.calls (underlying z)-(B+Q*underlying z)| ≤e := by
    have a := all z
    dsimp only [err] at a
    rw [immediateExit sw t hb,immediateExit st t target] at a
    simpa [finalAt,hz,payout] using a
  have bound := threeErrors b.calls p b.cash B Q e d hd9 hf he
  have den : 0<12000-2*d := by dsimp [d]; linarith
  obtain ⟨z,eq⟩ := attain
  have lower := (div_le_iff₀ den).mpr (by linarith only [bound] :
         5100*d*Q≤e*(12000-2*d))
  have hpos : 0 < 5100*d*Q/(12000-2*d) := div_pos (mul_pos (mul_pos (by norm_num) hd) hQ) den
  refine ⟨z,residualPos _ _,hpos,?_⟩
  change 5100*d*Q/(12000-2*d) ≤ err z
  rw [eq]; exact lower

theorem positiveMiss {W T:Time→Leaf→ℝ} (sw:CanTrade W)(st:CanTrade T)(t:Pre)
 (B Q:ℝ)(hq:0<Q)(target:Funds T t none ⟨B,Q,[]⟩)
 (b:Book)(hb:Funds W t none b)(stockless:b.shares=0)(h:Pure b.calls):
 ∃z:Side, 0<mass (some (t,z))/atomSum t.castSucc none (fun _=>1) ∧
   W 81 (some (t,z))≠T 81 (some (t,z)):= by
  obtain ⟨z,hz,strict,lower⟩ := fundedSeparation sw st t B Q hq target b hb stockless h
  refine ⟨z, ?_, sub_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le strict lower))⟩
  rwa [(childFractions t).2 z]

/-- 每重已经持有的股数与自由现金分账后相加；相同节点去同一张支付表作比较。 -/
theorem tierMiss {n:ℕ} (q cash:Fin n→ℝ)(hq:∀i,0≤q i)(hn:∃i,0<q i)
 {W T:Time→Leaf→ℝ}(sw:CanTrade W)(st:CanTrade T)(t:Pre)
 (target:Funds T t none ⟨∑ i,cash i,∑ i,q i,[]⟩)
 (b:Book)(hb:Funds W t none b)(hs:b.shares=0)(hp:Pure b.calls):
 ∃z:Side,0<mass (some (t,z))/atomSum t.castSucc none (fun _=>1) ∧ W 81 (some (t,z))≠T 81 (some (t,z)):=by
 obtain ⟨i,hi⟩:=hn
 have hsum:0<∑i,q i:=Finset.sum_pos' (fun j _=>hq j) ⟨i,Finset.mem_univ _,hi⟩
 exact positiveMiss sw st t _ _ hsum target b hb hs hp

/-- 任意层数的实际正股合计持过下一拍，则到期财富错配的条件概率严格为正。 -/
theorem tierMissEvent {n : ℕ} (q c : Fin n → ℝ) (hq : ∀i,0≤q i) (hn : ∃i,0<q i)
    {W T : Time → Leaf → ℝ} (sw:CanTrade W) (st:CanTrade T) (t:Pre)
    (target : Funds T t none ⟨∑i,c i,∑i,q i,[]⟩)
    (b:Book) (hb:Funds W t none b) (hs:b.shares=0) (hp:Pure b.calls) :
    0 < historyMean t.castSucc none (fun v => if W 81 v ≠ T 81 v then 1 else 0) := by
  classical
  rw [historyMean_eq_cond]
  obtain ⟨z,_,miss⟩ := tierMiss q c hq hn sw st t target b hb hs hp
  apply div_pos _ (atomPositive _ _)
  unfold atomSum
  apply Finset.sum_pos'
  · intro i _; by_cases h : W 81 i ≠ T 81 i <;> by_cases a : seen t.castSucc i=seen t.castSucc none <;> simp [h,a,(massPos i).le]
  · refine ⟨some (t,z),Finset.mem_univ _,?_⟩
    simp [seen,miss,massPos]

end
end
end ChanLab.Fin.CallReplication
