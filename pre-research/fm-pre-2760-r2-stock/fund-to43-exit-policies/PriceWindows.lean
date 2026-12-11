import Bounds
namespace Policies
open TO43 Chan.Defs.Order
/-- 在已买至旧三卖的闭区间内编码报价常量事实，不生成卖点。 -/
def paysGG (n : Nat) : Bool := decide (n ≤ 2203 ∨
    2205 ≤ n ∧ n ≤ 2210 ∨ 2224 ≤ n ∧ n ≤ 2227 ∨
    2232 ≤ n ∧ n ≤ 2253 ∨ 2259 ≤ n ∧ n ≤ 2260)

def windowsOK : Nat → H → Bool
  | _,[] => true
  | n,b::xs => (decide (19000 ≤ b.lo) == paysGG n) && windowsOK (n+1) xs

set_option maxRecDepth 80000
set_option maxHeartbeats 4000000
theorem actual_windows : windowsOK 1197 ((tape.drop 1196).take 1265) = true := by decide +kernel

theorem at_window {xs : H} {n i : Nat} {b : Bar Int} (ok : windowsOK n xs = true)
    (atBar : xs[i]? = some b) : 19000 ≤ b.lo ↔ paysGG (n+i) := by
  induction xs generalizing n i with
  | nil => simp at atBar
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero =>
      simp at atBar; subst b
      have eq : decide (19000 ≤ x.lo) = paysGG n := beq_iff_eq.mp head
      simp only [Nat.add_zero]; rw [←eq]; simp
    | succ k =>
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih tail (show xs[k]? = some b from atBar)

open ChanLab.Fin.FundPriceExit
/-- 对任意新许可动作，若它在本切片某拍全量实成，同口径守界恰由
五个窗口（含首触过后的四次回升）决定。窗口不判定该动作是否获准。 -/
theorem receipt_window {e : Entry} {f : Row} {m : Match} {i : Nat}
    (clock : f.n = 1197+i)
    (quoteSource : ((tape.drop 1196).take 1265)[i]? = some f.bar)
    (gg : e.sig.gg = 19000) (executed : m = sale unitVenue e.pos.purchase.account 0 ⟨(f.bar.lo:ℚ),1⟩) (one : m.qty = 1)
    (holding : e.pos.purchase.account.shares = 1)
    (cost : e.pos.purchase.account.bought = e.pos.purchase.quote.px) :
    m.account.shares = 0 ∧
    (e.pos.purchase.account.bought - (m.account.received-e.pos.purchase.account.received)
      ≤ e.pos.purchase.quote.px - (e.sig.gg:ℚ) ↔ paysGG f.n) := by
  obtain ⟨flat,iff⟩ := single_share_match executed one holding cost
  refine ⟨flat,iff.trans ?_⟩
  rw [gg,clock]
  exact_mod_cast at_window actual_windows quoteSource

end Policies
