module

public import ChanLab.Proved.Fin.FundPriceExit.Bounds
import Mathlib.Tactic.NormNum

@[expose] public section
namespace ChanLab.Fin.FundPriceExit.Controls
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

end ChanLab.Fin.FundPriceExit.Controls
