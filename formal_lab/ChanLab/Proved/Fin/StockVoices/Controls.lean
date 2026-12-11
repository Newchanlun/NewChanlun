module

public import ChanLab.Proved.Fin.StockVoices
import Mathlib.Tactic.IntervalCases

/-! # 同一入口的两项独立对照
#2760 独审见证：异手不一定能按净额成交；逐路径各有配额，不表示同一首拍配额能覆盖
两种未来的获售权。例中按返回回执读股数和钱。 -/

@[expose] public section

namespace ChanLab.Fin.StockVoices.Controls

open FundFills

-- 同价、零费、足资足券；买手数 2，卖手数 3。最大内配未必合法。
def lot23 : Venue := ⟨2,3,by decide,by decide, fun _ _ => 0, by simp⟩
def carry : Book := post lot23 (fresh 120) .buy 10 12
def opp (db ds : Nat) : Pair := ⟨lot23,fresh 80,carry,10,10,10,8,9,db,ds⟩
/-- 买每手 2 股、卖每手 3 股。净深度 (0,1) 不足；(2,3) 唯一可内配 6 股。
成功回执分别核对内部股数、外买卖股数、末仓、末现金和原账累计量。 -/
theorem unequal_lots :
    Valid carry ∧ (∀ x, (opp 0 1).execute? x = none) ∧
    (∀ x, ((opp 2 3).execute? x).isSome = true ↔ x = 6) ∧
    ((opp 2 3).execute? 6).map (fun r =>
      ((r.internalQty, r.marketBuy, r.marketSell), (r.buyer.shares, r.seller.shares),
       (r.buyer.cash, r.seller.cash), (r.buyer.qtyBought, r.seller.qtySold))) =
      some ((6, 2, 3), (8, 3), (0, 90), (8, 9)) := by
  refine ⟨post_valid (o := buy 12 10) (fresh_valid (by decide +kernel)) (by decide +kernel), ?_, ?_,
    by decide +kernel⟩
  · intro x
    cases he : (opp 0 1).execute? x with
    | none => rfl
    | some r =>
      have h := ((receipt_iff ..).mp he).1
      have ⟨b, _, bd, _⟩ := not_market_volume _ _ h
      change x + ((opp 0 1).actual x).1 = 8 at b
      change ((opp 0 1).actual x).1 ≤ 0 at bd
      have hx : x = 8 := by omega
      subst x; exact False.elim ((by decide +kernel : ¬(opp 0 1).success 8) h)
  · intro x; constructor
    · intro h
      obtain ⟨r, he⟩ := Option.isSome_iff_exists.mp h
      have hs := ((receipt_iff ..).mp he).1
      have bound : x ≤ 8 := hs.1.1
      interval_cases x <;> first | rfl | exact False.elim ((by decide +kernel : ¬ _) hs)
    · rintro rfl; decide +kernel

def sides (b s : Nat) : Side → Nat | .buy => b | .sell => s
def names := [false, true]
def fee2 : Venue := ⟨1, 1, by decide, by decide, fun _ _ => 2, by intros; decide +kernel⟩
def small (px : ℚ) : Desk Bool :=
  ⟨fee2, fun _ => fresh 26, fun _ => buy 3 8, fun _ => px⟩
-- 两条路径同首拍；当且仅当有两股首拍买深度，才有一份配给能覆盖两个未来。
def later (a : Bool → Nat) (k : Bool) :=
  fill fee2 ((small 8).after k ((small 8).hit k (a k))) (sell 1 11) 11 1
def putOne (k i : Bool) : Nat := if i = k then 1 else 0
theorem separate_paths : ∀ k, ∃ a, (small 8).within names (sides 1 0) a ∧ later a k = 1 := by
  intro k; refine ⟨putOne k,?_,?_⟩
  · intro s; cases s <;> cases k <;> decide +kernel
  · cases k <;> decide +kernel
theorem common_capacity (d : Nat) :
    (∃ a, (small 8).within names (sides d 0) a ∧ ∀ k, later a k = 1) ↔ 2 ≤ d := by
  constructor
  · rintro ⟨a,h,works⟩
    have owns (k : Bool) : 1 ≤ a k := by
      have hq := fill_legal fee2 ((small 8).after k ((small 8).hit k (a k))) (sell 1 11) 11 1
      change legal _ _ _ _ (later a k) at hq
      rw [works k] at hq
      rcases hq with hzero | ⟨_,_,_,hs,_⟩
      · omega
      · have owned := hs rfl
        change 1 ≤ 0 + (small 8).hit k (a k) at owned
        have hd : (small 8).hit k (a k) ≤ a k := le_trans (fill_le ..) (min_le_right ..)
        omega
    have hh := h Side.buy
    change a false + (a true + 0) ≤ d at hh
    have h0 := owns false
    have h1 := owns true
    omega
  · intro hd; refine ⟨fun _ => 1,?_,?_⟩
    · intro s; cases s
      · exact hd
      · exact Nat.le_refl 0
    · intro k; cases k <;> decide +kernel

end ChanLab.Fin.StockVoices.Controls
