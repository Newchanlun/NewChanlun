module
public import G11.Bounds
import Mathlib.Tactic.NormNum

@[expose] public section
namespace G11.Controls
open FundFills


def name := "甲/正股/一重"
def auth (limit : ℚ) : Permit := ⟨"sim:risk/甲/1",name,100,limit⟩
def position (n : Nat) := enter unitVenue name (n*110) n 110 ⟨110,n⟩
def run (n : Nat) (l : ℚ) (ts : List Quote) :=
  execute unitVenue (position n) (some (auth l)) ts

def gap : List Quote := [⟨90,0⟩,⟨92,1⟩]
def noGap (d : Nat) : List Quote := [⟨102,2⟩,⟨100,d⟩,⟨90,2⟩]
def offset : List Quote := [⟨102,2⟩,⟨100,0⟩,⟨110,1⟩,⟨90,1⟩]

theorem gap_at_high :
    summary (run 1 0 gap) = ⟨name,some (auth 0).ref,some 0,1,110,0,1,0,92,0,92,some 18⟩ ∧
    lines (run 1 0 gap) = [(90,0,0,1,0),(92,1,1,0,92)] ∧ (18:ℚ)>110-100 := by decide +kernel

/-- 相同价格上界下，任意深度、任意切片，只要该股确实清仓，毛亏至少 18 元。 -/
theorem gap_any_depth (ts : List Quote) (ceiling : ∀ t ∈ suffix 100 ts, t.px ≤ 92)
    {loss : ℚ} (h : realized? (run 1 0 ts) = some loss) : 18 ≤ loss := by
  have e := capped_exit unitVenue (position 1) (auth 0) ts 110 92 rfl
    (by decide +kernel) ceiling h
  rw [show (position 1).purchase.account.shares = 1 by decide +kernel] at e
  norm_num at e; exact e

theorem thin_actual :
    summary (run 2 0 (noGap 1)) = ⟨name,some (auth 0).ref,some 1,2,220,0,2,0,190,0,190,some 30⟩ ∧
    lines (run 2 0 (noGap 1)) = [(100,1,1,1,100),(90,2,1,0,190)] ∧
    (190:ℚ)/2 = 95 ∧ (30:ℚ)/2 = 15 ∧ (30:ℚ)>2*(110-100) := by decide +kernel

/-- 没有重选路径或改限价：同一买入同一许可，与上一例逐拍价格相同；
唯一改动是首触分给本单 2 股，下一拍即使出现 90 也没仓可卖。 -/
theorem depth_control :
    (noGap 1).map Quote.px = (noGap 2).map Quote.px ∧
    summary (run 2 0 (noGap 2)) = ⟨name,some (auth 0).ref,some 1,2,220,0,2,0,200,0,200,some 20⟩ ∧
    lines (run 2 0 (noGap 2)) = [(100,2,2,0,200),(90,2,0,0,200)] := by decide +kernel

/-- 两股总回款 200；一笔低于 G。另一端的 110 是风险单触发后的反弹成交。 -/
theorem offset_control :
    lines (run 2 0 offset) = [(100,0,0,2,0),(110,1,1,1,110),(90,1,1,0,200)] ∧
    summary (run 2 0 offset) = ⟨name,some (auth 0).ref,some 1,2,220,0,2,0,200,0,200,some 20⟩ ∧
    (90:ℚ)<100 := by decide +kernel

/-- 用 G 本身挂卖，90 有分配也不跨限价；没有这一股的回款。
相同坏行情若根本没有给该重授权（或只给另一重），首触不能启动卖出。 -/
theorem guard_controls :
    lines (run 2 100 (noGap 1)) = [(100,1,1,1,100),(90,2,0,1,100)] ∧
    (run 2 100 (noGap 1)).sales.book.received = 100 ∧ realized? (run 2 100 (noGap 1)) = none ∧
    lines (run 1 100 gap) = [(90,0,0,1,0),(92,1,0,1,0)] ∧ realized? (run 1 100 gap) = none ∧
    summary (execute unitVenue (position 2) none (noGap 1)) =
      ⟨name,none,none,2,220,0,0,2,0,0,0,none⟩ ∧
    summary (execute unitVenue (position 2) (some {(auth 0) with owner := "乙"}) (noGap 1)) =
      ⟨name,none,none,2,220,0,0,2,0,0,0,none⟩ := by decide +kernel

/-- 申报两股实买一股，只能对这一股结算；零实买则不报整仓损失。 -/
theorem entry_control :
    summary (execute unitVenue (enter unitVenue name 220 2 110 ⟨110,1⟩) (some (auth 0)) (noGap 2)) =
      ⟨name,some (auth 0).ref,some 1,1,110,110,1,0,100,0,210,some 10⟩ ∧
    realized? (execute unitVenue (enter unitVenue name 220 2 110 ⟨110,0⟩) (some (auth 0)) (noGap 2)) =
      none := by decide +kernel

def fee1 : Venue := ⟨1,1,by decide,by decide,fun _ _ => 1, by intros; decide +kernel⟩
/-- 同价分两片卖出：买一次、卖两次各收 1 元；不是把毛亏 20 当净亏。 -/
theorem fee_control :
    summary (execute fee1 (enter fee1 name 221 2 110 ⟨110,2⟩) (some (auth 100))
      [⟨100,1⟩,⟨100,1⟩]) = ⟨name,some (auth 100).ref,some 0,2,220,0,2,0,200,3,198,some 20⟩ ∧
    (221:ℚ)-198 = 23 := by decide +kernel

def costlySell : Venue := ⟨1,1,by decide,by decide,
  (fun s _ => match s with | .buy => 0 | .sell => 101),by intro s x hx; cases s <;> decide +kernel⟩
/-- 价足量足仍不能垫卖费：原账没有可贴的 1 元，报价 100 的一股实际零成。 -/
theorem cash_guard :
    summary (execute costlySell (enter costlySell name 110 1 110 ⟨110,1⟩) (some (auth 0))
      [⟨100,1⟩]) = ⟨name,some (auth 0).ref,some 0,1,110,0,0,1,0,0,0,none⟩ := by decide +kernel

/-- 同一许可下存在守界后市，不是所有可行后市守界。 -/
theorem exists_not_forall :
    (∃ d : Nat, Kept 110 100 (run 2 0 (noGap d))) ∧
    ¬ (∀ d : Nat, Kept 110 100 (run 2 0 (noGap d))) := by
  constructor
  · exact ⟨2,20,by decide +kernel,by decide +kernel⟩
  · intro h
    obtain ⟨loss, he, cap⟩ := h 1
    have e : realized? (run 2 0 (noGap 1)) = some 30 := by decide +kernel
    rw [e,Option.some.injEq] at he
    subst loss; exact (by decide +kernel : ¬ ((30:ℚ) ≤ (run 2 0 (noGap 1)).position.purchase.account.shares * (110-100))) cap

end G11.Controls
