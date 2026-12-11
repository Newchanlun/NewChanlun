import Priority
import Crossing
namespace StockVoices.Cases
open FundFills

def v5 : Venue := ⟨1,1,by decide +kernel,by decide +kernel,fun _ _ => 5,by intros; decide +kernel⟩
def both : List Bool := [false,true]
def desk (size : Nat) (c : Bool → ℚ) : Desk Bool :=
  ⟨v5,fun i => fresh (c i),fun _ => buy size 10,fun _ => 10⟩
def buyDepth (k : Nat) : Side → Nat | .buy => k | .sell => 0
def one := desk 1 (fun _ => 15)
def two := desk 2 (fun _ => 25)
def mask (i : Bool) (j : Bool) : Nat := if j=i then 1 else 0

/-- 两只一股委托、一个市场卖出量：逐重账户、整手和单独独占深度均合格，合起来不能全成。 -/
theorem clash :
    (∀ i, one.hit i 1 = 1) ∧ ¬one.realizes both (buyDepth 1) (fun _ => 1) := by
  constructor
  · intro i; cases i <;> decide +kernel
  · intro h
    have hc := ((joint_iff ..).mp h).2 Side.buy
    change 2 ≤ 1 at hc
    omega

/-- 固定优先级不能实现允许配给可实现的 (1,1)，交换顺序也不能；两位优先时总量都等于 2。 -/
theorem throttle :
    two.realizes both (buyDepth 2) (fun _ => 1) ∧
    two.priority both (buyDepth 2) = [2,0] ∧ two.priority both.reverse (buyDepth 2) = [2,0] := by
  refine ⟨⟨fun _ => 1,?_,?_⟩,by decide +kernel,by decide +kernel⟩
  · intro s; cases s <;> decide +kernel
  · intro i _; cases i <;> decide +kernel

/-- 同为总股数 1、总现金 15，逐重敞口互换。按原账逐重读出现金、股数及费用。 -/
theorem same_total_ne_desk :
    (∀ k,one.realizes both (buyDepth 1) (mask k)) ∧
    (both.map fun i => ((one.after i (mask false i)).cash,(one.after i (mask false i)).shares,
      (one.after i (mask false i)).fees)) = [(0,1,5),(15,0,0)] ∧
    (both.map fun i => ((one.after i (mask true i)).cash,(one.after i (mask true i)).shares,
      (one.after i (mask true i)).fees)) = [(15,0,0),(0,1,5)] := by
  refine ⟨?_,by decide +kernel,by decide +kernel⟩
  intro k
  refine ⟨mask k,?_,?_⟩
  · intro s; cases k <;> cases s <;> decide +kernel
  · intro j _; cases k <;> cases j <;> decide +kernel

/-- 总有 30 元、共有 2 股深度，仍不能拿乙的现金替甲贴 1 元成交费。 -/
def splitCash := desk 1 (fun k => if k then 16 else 14)
theorem own_cash :
    splitCash.priority both (buyDepth 2) = [0,1] ∧
    one.priority both (buyDepth 2) = [1,1] ∧
    (splitCash.book false).cash + (splitCash.book true).cash = (one.book false).cash + (one.book true).cash ∧
    (one.after false 1).fees + (one.after true 1).fees = 10 ∧
    charge v5 .buy 10 2 = 5 := by decide +kernel

/-- 卖方的一股由原版合法的 10 元买入并付 5 元取得。 -/
def seller : Book := post v5 (fresh 15) .buy 10 1
def pair (d : Nat) : Pair := ⟨v5,fresh 15,seller,10,10,10,1,1,d,d⟩
instance (a : Pair) (x : Nat) : Decidable (a.crossOK x) := by unfold Pair.crossOK; infer_instance
instance (a : Pair) (x : Nat) : Decidable (a.success x) := by unfold Pair.success; infer_instance

theorem crossing_vs_external :
    Valid seller ∧ ¬(pair 0).success 0 ∧ (pair 0).success 1 ∧ (pair 0).actual 1 = (0,0) ∧
    (pair 1).success 0 ∧ (pair 1).actual 0 = (1,1) ∧
    ((pair 0).ib 1).cash = 5 ∧ ((pair 0).isell 1).cash = 10 ∧
    (post v5 ((pair 1).ib 0) .buy 10 1).cash = 0 ∧
    (post v5 ((pair 1).isell 0) .sell 10 1).cash = 5 := by
  refine ⟨post_valid (o := buy 1 10) (fresh_valid (by decide +kernel)) (by decide +kernel),?_⟩
  decide +kernel

/-- 上一拍的收单仅揭示一股可分配；下一拍才公布哪一本账可卖。
第二笔真实撮合仍只读这一本账的实际股数，不能把另一重的股借过来。 -/
def nextFill (caps : Bool → Nat) (who : Bool) :=
  fill v5 (one.after who (one.hit who (caps who))) (sell 1 25) 25 1

theorem pathwise : ∀ k, ∃ caps, one.within both (buyDepth 1) caps ∧ nextFill caps k = 1 := by
  intro k; refine ⟨mask k,?_,?_⟩
  · intro s; cases s <;> cases k <;> decide +kernel
  · cases k <;> decide +kernel

theorem next_owned (caps : Bool → Nat) (k : Bool) :
    nextFill caps k ≤ one.hit k (caps k) := by
  have h := fill_legal v5 (one.after k (one.hit k (caps k))) (sell 1 25) 25 1
  rcases h with hz | ⟨_,_,_,hv,_⟩
  · change nextFill caps k = 0 at hz; omega
  · have hh := hv rfl
    simpa [nextFill,one,desk,Desk.after,Desk.side,buy,post,fresh,sell] using hh

theorem not_online : ¬∃ caps, one.within both (buyDepth 1) caps ∧ ∀ k, nextFill caps k = 1 := by
  rintro ⟨caps,h,all⟩
  have hb := next_owned caps false; have hs := next_owned caps true
  have hf : one.hit false (caps false) ≤ caps false := le_trans (fill_le ..) (min_le_right ..)
  have ht : one.hit true (caps true) ≤ caps true := le_trans (fill_le ..) (min_le_right ..)
  have hf' := all false; have ht' := all true; have hd := h Side.buy
  change caps false + (caps true + 0) ≤ 1 at hd
  omega
theorem next_actual_cash :
    (post v5 (one.after false (one.hit false (mask false false))) .sell 25 (nextFill (mask false) false)).cash = 20 ∧
    (post v5 (one.after false (one.hit false (mask true false))) .sell 25 (nextFill (mask true) false)).cash = 15 :=
  by decide +kernel
end StockVoices.Cases
