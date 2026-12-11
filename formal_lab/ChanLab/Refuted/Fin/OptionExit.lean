module

public import ChanLab.Proved.Fin.OptionExit.TwoLoss

/-! # 单重期权与正股：哪些少亏保证不成立？
取同一行的两个实际退出结果；分支比较共用期权买后状态，股账须给出完整平仓回执。 -/
namespace ChanLab.Fin.OptionExit
open ChanLab.Fin.Prefix OptionClose

@[expose] public section

/-- 同路两账都亏、期权净回款非负且实亏未超过实付，就一定不比正股多亏？ -/
def CapImpliesNoWorse : Prop :=
  ∀ (s : Seat) (f : Fill) (e : ExitLeg) (n : Nat) (stock : FundFills.Book) (L : ℚ),
    let held := ((Action.buy f).execute s).2
    let loss := (e.action.execute held).2.b.netCost - s.b.netCost
    s.b.oldN = 0 → (Action.buy f).filled s → e.action.filled held → e.flat held →
    Stock.closedLoss n stock = some L → 0 < L → 0 ≤ e.net held →
    0 < loss → loss ≤ f.gross + f.fee → loss ≤ L

/-- 两条共同后续都已实退且双方都亏。若期权在此支持上的最大亏损较小，就逐支不多亏？ -/
def SmallerWorstImpliesNoWorse : Prop :=
  ∀ (s : Seat) (f : Fill) (e : Bool → ExitLeg) (n : Nat)
      (stock : Bool → FundFills.Book) (L : Bool → ℚ),
    let held := ((Action.buy f).execute s).2
    let loss := fun u => ((e u).action.execute held).2.b.netCost - s.b.netCost
    s.b.oldN = 0 → (Action.buy f).filled s →
    (∀ u, (e u).action.filled held ∧ (e u).flat held ∧ Stock.closedLoss n (stock u) = some (L u) ∧
      0 < L u ∧ 0 < loss u) →
    max (loss false) (loss true) < max (L false) (L true) → ∀ u, loss u ≤ L u

/-- 在给定联合支持的每个情景都严格少亏，能否任意错开两个情景再比较？ -/
def JointWinsAllowMixing : Prop :=
  ∀ (A : ℚ) (V L : Bool → ℚ), (∀ u, 0 ≤ V u ∧ paidLoss A (V u) < L u) →
    ∀ u v, paidLoss A (V u) < L v

end

public section
set_option maxRecDepth 10000

open Paths in
theorem CapImpliesNoWorse_refuted : ¬ CapImpliesNoWorse := by
  intro claim
  have h := claim (initial 1100) ⟨series,200,3/2,0,true⟩ (closingLeg d 0 200) 100 (sharesOut d)
    (shareLoss d) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by change (200 : Nat) = _; decide +kernel)
    (allClosed d).1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert h; decide +kernel

open Paths TwoLoss in
theorem SmallerWorstImpliesNoWorse_refuted : ¬ SmallerWorstImpliesNoWorse := by
  intro claim
  let exit := fun u => ExitLeg.expiry (fixingFor t 2 (spot u) 0)
  have h := claim (initialFor (seriesOf t) 1600) ⟨seriesOf t,200,q,0,true⟩ exit 100 sb sl
    (by decide +kernel) (by decide +kernel) (by intro u; cases u <;> simp only [exit, ExitLeg.flat, true_and] <;> decide +kernel)
    (by decide +kernel) true
  revert h; decide +kernel

open Paths in
theorem JointWinsAllowMixing_refuted : ¬ JointWinsAllowMixing := by
  intro claim
  let w := fun (u : Bool) => if u then uu else dd
  have h := claim paid (fun u => optionNet (w u)) (fun u => shareLoss (w u))
    (by intro u; cases u <;> decide +kernel) false true
  exact jointNotRectangle.2.2.1 h

end
end ChanLab.Fin.OptionExit
