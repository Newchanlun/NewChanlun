module

public import ChanLab.Proved.Fin.StockVoices.Allocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # 同价内部交割与外部实成
另获内部交割授权后才使用 Pair；一个 price 同时用于内部与两条外腿。actual、
trialBuyer、trialSeller 是给定内配量后的试算，最终结算使用公开入口的 execute?。 -/

@[expose] public section

namespace ChanLab.Fin.StockVoices

open FundFills

/-- 内部配对制度只用于反事实比较。内部分录不收外部市场费，但仍查双方限价、整手、现金与现股。 -/
def internalVenue (v : Venue) : Venue := {v with fee := fun _ _ => 0, fee_nonneg := by simp}
def buy (q : Nat) (p : ℚ) : Order := ⟨.buy,q,p⟩
def sell (q : Nat) (p : ℚ) : Order := ⟨.sell,q,p⟩

structure Pair where
  venue : Venue
  (buyer seller : Book)
  price : ℚ
  (buyLimit sellLimit : ℚ)
  (buyTarget sellTarget : Nat)
  (buyDepth sellDepth : Nat)

/-- x 股以公示的内部价先在两本有标签的账间交割；两边剩余部分才去真实市场，各付自己的市场费。
内部与两条外腿共用 a.price；外部印花/手续费由 venue 而非互抵决定。 -/
def Pair.crossOK (a : Pair) (x : Nat) : Prop :=
  x ≤ a.buyTarget ∧ x ≤ a.sellTarget ∧
  legal (internalVenue a.venue) a.buyer (buy a.buyTarget a.buyLimit) a.price x ∧
  legal (internalVenue a.venue) a.seller (sell a.sellTarget a.sellLimit) a.price x
def Pair.ib (a : Pair) (x : Nat) := post (internalVenue a.venue) a.buyer .buy a.price x
def Pair.isell (a : Pair) (x : Nat) := post (internalVenue a.venue) a.seller .sell a.price x
def Pair.bo (a : Pair) (x : Nat) := buy (a.buyTarget-x) a.buyLimit
def Pair.so (a : Pair) (x : Nat) := sell (a.sellTarget-x) a.sellLimit
def Pair.actual (a : Pair) (x : Nat) : Nat × Nat :=
  (fill a.venue (a.ib x) (a.bo x) a.price a.buyDepth,
   fill a.venue (a.isell x) (a.so x) a.price a.sellDepth)
def Pair.success (a : Pair) (x : Nat) := a.crossOK x ∧
  a.actual x = (a.buyTarget-x,a.sellTarget-x)

/-- 对指定配对量，检完这两组分录和两项共享深度，即与实际执行两腿全成等价；不要求费率单调。 -/
theorem split_iff (a : Pair) (x : Nat) :
    a.success x ↔ a.crossOK x ∧
    ((a.bo x).left ≤ a.buyDepth ∧ legal a.venue (a.ib x) (a.bo x) a.price (a.bo x).left) ∧
    ((a.so x).left ≤ a.sellDepth ∧ legal a.venue (a.isell x) (a.so x) a.price (a.so x).left) := by
  unfold Pair.success Pair.actual
  change (_ ∧ (_,_) = ((a.bo x).left,(a.so x).left)) ↔ _
  rw [Prod.mk.injEq,full_iff,full_iff]

theorem not_market_volume (a : Pair) (x : Nat) (h : a.success x) :
    x + (a.actual x).1 = a.buyTarget ∧ x + (a.actual x).2 = a.sellTarget ∧
    (a.actual x).1 ≤ a.buyDepth ∧ (a.actual x).2 ≤ a.sellDepth := by
  obtain ⟨hc,ha⟩ := h
  obtain ⟨hb,hs,_,_⟩ := hc
  have h₁ := fill_le a.venue (a.ib x) (a.bo x) a.price a.buyDepth
  have h₂ := fill_le a.venue (a.isell x) (a.so x) a.price a.sellDepth
  change _ ≤ min _ _ at h₁ h₂
  have ub := min_le_right (a.bo x).left a.buyDepth
  have us := min_le_right (a.so x).left a.sellDepth
  have eqb := congrArg Prod.fst ha
  have eqs := congrArg Prod.snd ha
  simp only [Pair.actual] at eqb eqs ⊢
  omega

theorem internal_cash_conserved (a : Pair) (x : Nat) :
    (a.ib x).cash + (a.isell x).cash = a.buyer.cash + a.seller.cash := by
  simp only [Pair.ib,Pair.isell,post_cash,cashMove]
  by_cases hx : x=0 <;> simp [charge,internalVenue,hx] ; ring

theorem internal_shares_conserved (a : Pair) (x : Nat) (h : a.crossOK x) :
    (a.ib x).shares + (a.isell x).shares = a.buyer.shares + a.seller.shares := by
  obtain ⟨_,_,_,hs⟩ := h
  have hx : x ≤ a.seller.shares := by
    rcases hs with rfl | ⟨_,_,_,h,_⟩
    · omega
    · exact h rfl
  simp [Pair.ib,Pair.isell,post]; omega

/-- 净额不是按零费用一笔虚构的外单。成交后的两笔外部费用要分别记录。 -/
theorem external_fees (a : Pair) (x : Nat) :
    (post a.venue (a.ib x) .buy a.price (a.actual x).1).fees +
    (post a.venue (a.isell x) .sell a.price (a.actual x).2).fees =
    a.buyer.fees + a.seller.fees +
    charge a.venue .buy a.price (a.actual x).1 +
    charge a.venue .sell a.price (a.actual x).2 := by
  simp only [post,Pair.ib,Pair.isell]
  by_cases hx : x=0 <;> simp [charge,internalVenue,hx] <;> ring

theorem zero_is_external (a : Pair) :
    a.success 0 ↔
    fill a.venue a.buyer (buy a.buyTarget a.buyLimit) a.price a.buyDepth = a.buyTarget ∧
    fill a.venue a.seller (sell a.sellTarget a.sellLimit) a.price a.sellDepth = a.sellTarget := by
  simp [Pair.success,Pair.crossOK,Pair.actual,Pair.ib,Pair.isell,Pair.bo,Pair.so,legal]

def Pair.trialBuyer (a : Pair) (x : Nat) :=
  post a.venue (a.ib x) .buy a.price (a.actual x).1
def Pair.trialSeller (a : Pair) (x : Nat) :=
  post a.venue (a.isell x) .sell a.price (a.actual x).2

theorem cross_final (a : Pair) (x : Nat) (h : a.success x)
    (hb : Valid a.buyer) (hs : Valid a.seller) :
    Valid (a.trialBuyer x) ∧ Valid (a.trialSeller x) ∧
    (a.trialBuyer x).shares = a.buyer.shares+a.buyTarget ∧
    (a.trialSeller x).shares = a.seller.shares-a.sellTarget := by
  have hc := h.1
  have vi := post_valid hb hc.2.2.1
  have vs := post_valid hs hc.2.2.2
  have v₁ := post_valid (b := a.ib x) vi (fill_legal a.venue (a.ib x) (a.bo x) a.price a.buyDepth)
  have v₂ := post_valid (b := a.isell x) vs (fill_legal a.venue (a.isell x) (a.so x) a.price a.sellDepth)
  refine ⟨v₁,v₂,?_,?_⟩
  · have he := (not_market_volume a x h).1
    simp only [Pair.trialBuyer,Pair.ib,post]; omega
  · have he := (not_market_volume a x h).2.1
    simp only [Pair.trialSeller,Pair.isell,post]; omega

theorem netNecessary (a : Pair) (x : Nat) (h : a.success x) :
    a.buyTarget - a.sellTarget ≤ a.buyDepth ∧ a.sellTarget - a.buyTarget ≤ a.sellDepth := by
  have hq := not_market_volume a x h
  omega

/-- 共手数、零费、同一内外价且两声部各自预先足资足券时，净外需在两侧深度内即足够。
其余情况使用 split_iff，不拿净额当普遍的充分性。 -/
theorem net_sufficient (a : Pair) (hp : 0 < a.price) (hlb : a.price ≤ a.buyLimit)
    (hls : a.sellLimit ≤ a.price) (hb : (a.buyTarget:ℚ)*a.price ≤ a.buyer.cash)
    (hs : a.sellTarget ≤ a.seller.shares) (hc : 0 ≤ a.seller.cash)
    (hfee : ∀ s z, a.venue.fee s z = 0) (hl : a.venue.buyLot = a.venue.sellLot)
    (db : a.venue.buyLot ∣ a.buyTarget) (ds : a.venue.buyLot ∣ a.sellTarget)
    (hd : a.buyTarget - a.sellTarget ≤ a.buyDepth ∧ a.sellTarget - a.buyTarget ≤ a.sellDepth) :
    a.success (min a.buyTarget a.sellTarget) := by
  let x := min a.buyTarget a.sellTarget
  have xb : x ≤ a.buyTarget := min_le_left ..
  have xs : x ≤ a.sellTarget := min_le_right ..
  have dx : a.venue.buyLot ∣ x := by
    rcases le_total a.buyTarget a.sellTarget with h | h
    · simpa [x,min_eq_left h] using db
    · simpa [x,min_eq_right h] using ds
  have hwhile : 0 ≤ a.buyer.cash - x*a.price := by
    have hh : (x:ℚ) ≤ a.buyTarget := by exact_mod_cast xb
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
  have hxs : x ≤ a.seller.shares := xs.trans hs
  have icash : ∀ s p n, charge (internalVenue a.venue) s p n = 0 := by
    intro s p n; simp [charge,internalVenue]
  have ocash : ∀ s p n, charge a.venue s p n = 0 := by
    intro s p n; simp [charge,hfee]
  have hcross : a.crossOK x := by
    refine ⟨xb,xs,Or.inr ⟨hp,hlb,dx,by simp [buy],?_⟩,
      Or.inr ⟨hp,hls,by simpa [lot,sell,internalVenue,← hl] using dx,fun _ => hxs,?_⟩⟩
    · simp only [cashMove,buy,icash,sub_zero]; linarith
    · simp only [cashMove,sell,icash,sub_zero]; positivity
  apply (split_iff ..).mpr
  change a.crossOK x ∧ _
  refine ⟨hcross,⟨?_, Or.inr ⟨hp,hlb, Nat.dvd_sub db dx,by simp [Pair.bo,buy],?_⟩⟩,
    ⟨?_, Or.inr ⟨hp,hls,?_,?_,?_⟩⟩⟩
  · change a.buyTarget-x ≤ a.buyDepth
    dsimp [x]; omega
  · change 0 ≤ (a.ib x).cash + cashMove _ .buy _ (a.buyTarget-x)
    simp only [Pair.ib,post_cash,cashMove,icash,ocash,sub_zero]
    rw [Nat.cast_sub xb]; linarith
  · change a.sellTarget-x ≤ a.sellDepth
    dsimp [x]; omega
  · simpa [lot,Pair.so,sell,← hl] using Nat.dvd_sub ds dx
  · change _ → a.sellTarget-x ≤ a.seller.shares-x
    intro _; omega
  · change 0 ≤ (a.isell x).cash + cashMove _ .sell _ (a.sellTarget-x)
    simp only [Pair.isell,post_cash,cashMove,icash,ocash,sub_zero]
    positivity

end ChanLab.Fin.StockVoices
