module

import ChanLab.Refuted.Fin.FundPriceExit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Fund G11 的独立消费者：相同总深度、不同分片；价格下界不一定可达。
沿用 #2634 科研独审的四股账，从公共入口读实际委托和资金。 -/
namespace ChanLabTools.FundPriceExitCases
open ChanLab.Fin.FundPriceExit FundFills

def who := "乙/独审"
def permit (l : ℚ) : Permit := ⟨"sim:review/乙/1", who, 100, l⟩
def venue : Venue := ⟨1, 2, by decide, by decide, fun _ _ => 3, by intros; decide +kernel⟩
def pos (v : Venue) := enter v who 451 6 110 ⟨110,4⟩
def run (v : Venue) (l : ℚ) (ts : List Quote) := execute v (pos v) (some (permit l)) ts
def tape (a b : Nat) : List Quote := [⟨0,8⟩, ⟨102,8⟩, ⟨100,a⟩, ⟨100,b⟩]
def splitTape := tape 1 3
def evenTape := tape 2 2

-- 相同价格、固定同一许可、同样四股累计深度；按拍整手，不跨拍攒余量。
example : depthSum 100 (suffix 100 splitTape) = 4 ∧
    depthSum 100 (suffix 100 evenTape) = 4 ∧
    summary (run venue 100 splitTape) =
      ⟨who,some (permit 100).ref,some 2,4,440,8,2,2,200,6,205,none⟩ ∧
    summary (run venue 100 evenTape) =
      ⟨who,some (permit 100).ref,some 2,4,440,8,4,0,400,9,402,some 40⟩ ∧
    lines (run venue 100 splitTape) = [(100,1,0,4,8),(100,3,2,2,205)] ∧
    lines (run venue 100 evenTape) = [(100,2,2,2,205),(100,2,2,0,402)] := by decide +kernel

-- 首触时只放入一张原卖单，续拍直接交原 settle，不手工重发。
def original : State := {book := (pos venue).purchase.account, first := .buy, live := some ⟨.sell,4,100⟩}
example : let s := settleTape venue original (suffix 100 splitTape)
          let f := settleTape venue original (suffix 100 evenTape)
          s.book = (run venue 100 splitTape).sales.book ∧ s.live = some ⟨.sell,2,100⟩ ∧
          f.book = (run venue 100 evenTape).sales.book ∧ f.live = none := by decide +kernel

-- 同一许可，单位手零费。两条可行路径都触及 100；一条实守，另一条留仓。
def shortTape : List Quote := [⟨0,8⟩,⟨102,8⟩,⟨100,2⟩,⟨99,8⟩]
def E (t : List Quote) := t = splitTape ∨ t = shortTape
theorem one_not_all :
    (∃ t, E t ∧ Kept 110 100 (run unitVenue 100 t)) ∧
    ¬ (∀ t, E t → Kept 110 100 (run unitVenue 100 t)) := by
  have rule := guaranteed_locked_iff (pos unitVenue) (permit 100) 110 E rfl rfl
    (enter_valid unitVenue who 451 6 110 ⟨110,4⟩ (by decide +kernel : (0:ℚ) ≤ 451)) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨splitTape, Or.inl rfl, 40, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro all
  exact (by decide +kernel : ¬ ((pos unitVenue).purchase.account.shares ≤
    depthSum 100 (suffix 100 shortTape))) (rule.mp all shortTape (Or.inr rfl))

-- 四股目标回款 400。零卖限价，首触无量，之后两股已收 400，尾两股守界的价格下界是 0。
def lastRun (x : ℚ) := run venue 0 [⟨100,0⟩,⟨200,2⟩,⟨x,2⟩]
theorem executable_tail (x : ℚ) :
    ((lastRun x).sales.book.shares = 0 ∧ 400 ≤ (lastRun x).sales.book.received) ↔ 0 < x := by
  have h := next_quote_on_path venue (pos venue) (permit 0) [] ⟨100,0⟩ [⟨200,2⟩] ⟨x,2⟩
    rfl (by simp) (by decide +kernel) (by decide +kernel)
  let b := (run venue 0 [⟨100,0⟩,⟨200,2⟩]).sales.book
  let start := (pos venue).purchase.account
  change ((lastRun x).sales.book.shares = 0 ∧ (start.shares:ℚ)*100 ≤
      (lastRun x).sales.book.received-start.received) ↔
    (b.shares ≤ 2 ∧ 0 < x ∧ 0 ≤ x ∧ venue.sellLot ∣ b.shares ∧
      charge venue .sell x b.shares ≤ b.cash+b.shares*x) ∧
    ((start.shares:ℚ)*100-(b.received-start.received))/b.shares ≤ x at h
  rw [show start.shares = 4 by decide +kernel, show start.received = 0 by decide +kernel,
    show b.shares = 2 by decide +kernel, show b.cash = 405 by decide +kernel,
    show b.received = 400 by decide +kernel, sub_zero] at h
  have c : charge venue .sell x 2 = 3 := rfl
  rw [c] at h
  norm_num only [Nat.cast_ofNat, sub_zero, sub_self, zero_div, Nat.reduceMul] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨⟨_, hx, _⟩, _⟩; exact hx
  · intro hx; exact ⟨⟨by decide, hx, hx.le, by decide, by linarith⟩, hx.le⟩

example : realized? (lastRun 0) = none ∧ realized? (lastRun (1/2)) = some 39 ∧
    (lastRun (1/2)).sales.book.cash = 403 ∧ (lastRun (1/2)).sales.book.fees = 9 := by decide +kernel

-- 回款 400；本金 451，实扣 9。含费亏损直接从回执读，而非把手续费再减一次。
example : let r := run venue 100 evenTape
    r.sales.book.received = 400 ∧ realized? r = some 40 ∧
    451 - r.sales.book.cash = 49 ∧ r.sales.book.fees = 9 := by decide +kernel

end ChanLabTools.FundPriceExitCases

namespace ChanLabTools.FundPriceExitGuards
open FundFills ChanLab.Fin.FundPriceExit ChanLab.Fin.FundPriceExit.Controls
/-- 用 G 本身挂卖，90 有分配也不跨限价；没有这一股的回款。
相同坏行情若根本没有给该重授权（或只给另一重），首触不能启动卖出。 -/
example :
    lines (run 2 100 (noGap 1)) = [(100,1,1,1,100),(90,2,0,1,100)] ∧
    (run 2 100 (noGap 1)).sales.book.received = 100 ∧ realized? (run 2 100 (noGap 1)) = none ∧
    lines (run 1 100 gap) = [(90,0,0,1,0),(92,1,0,1,0)] ∧ realized? (run 1 100 gap) = none ∧
    summary (execute unitVenue (position 2) none (noGap 1)) =
      ⟨name,none,none,2,220,0,0,2,0,0,0,none⟩ ∧
    summary (execute unitVenue (position 2) (some {(auth 0) with owner := "乙"}) (noGap 1)) =
      ⟨name,none,none,2,220,0,0,2,0,0,0,none⟩ := by decide +kernel

/-- 申报两股实买一股，只能对这一股结算；零实买则不报整仓损失。 -/
example :
    summary (execute unitVenue (enter unitVenue name 220 2 110 ⟨110,1⟩) (some (auth 0)) (noGap 2)) =
      ⟨name,some (auth 0).ref,some 1,1,110,110,1,0,100,0,210,some 10⟩ ∧
    realized? (execute unitVenue (enter unitVenue name 220 2 110 ⟨110,0⟩) (some (auth 0)) (noGap 2)) =
      none := by decide +kernel

def fee1 : Venue := ⟨1,1,by decide,by decide,fun _ _ => 1, by intros; decide +kernel⟩
/-- 同价分两片卖出：买一次、卖两次各收 1 元；不是把毛亏 20 当净亏。 -/
example :
    summary (execute fee1 (enter fee1 name 221 2 110 ⟨110,2⟩) (some (auth 100))
      [⟨100,1⟩,⟨100,1⟩]) = ⟨name,some (auth 100).ref,some 0,2,220,0,2,0,200,3,198,some 20⟩ ∧
    (221:ℚ)-198 = 23 := by decide +kernel

def costlySell : Venue := ⟨1,1,by decide,by decide,
  (fun s _ => match s with | .buy => 0 | .sell => 101),by intro s x hx; cases s <;> decide +kernel⟩
/-- 价足量足仍不能垫卖费：原账没有可贴的 1 元，报价 100 的一股实际零成。 -/
example :
    summary (execute costlySell (enter costlySell name 110 1 110 ⟨110,1⟩) (some (auth 0))
      [⟨100,1⟩]) = ⟨name,some (auth 0).ref,some 0,1,110,0,0,1,0,0,0,none⟩ := by decide +kernel

end ChanLabTools.FundPriceExitGuards
