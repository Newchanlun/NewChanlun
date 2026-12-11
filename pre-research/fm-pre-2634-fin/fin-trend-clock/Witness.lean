module
public import Result
import Mathlib.Tactic.IntervalCases
namespace FinTrend
open FinClockFrame Chan.Defs Chan.Defs.Dynamics Chan.Defs.Alt
open ChanLab.Fin.FiniteCallMarket ClockSeam
@[expose] public section
def H19 : List ℚ := [65249, 76520, 65351, 76622, 65453, 76724, 65555, 76826, 65657, 76928, 65759, 77030, 65861, 77132, 65963, 77234, 66065, 77335, 65997]
theorem actual19 : tape 19 18 none = H19 := by
  have h0 : cents (nearPrice 19 0 none) = 65249 := by apply nearTick <;> decide +kernel
  have h1 : cents (nearPrice 19 1 none) = 76520 := by apply nearTick <;> decide +kernel
  have h2 : cents (nearPrice 19 2 none) = 65351 := by apply nearTick <;> decide +kernel
  have h3 : cents (nearPrice 19 3 none) = 76622 := by apply nearTick <;> decide +kernel
  have h4 : cents (nearPrice 19 4 none) = 65453 := by apply nearTick <;> decide +kernel
  have h5 : cents (nearPrice 19 5 none) = 76724 := by apply nearTick <;> decide +kernel
  have h6 : cents (nearPrice 19 6 none) = 65555 := by apply nearTick <;> decide +kernel
  have h7 : cents (nearPrice 19 7 none) = 76826 := by apply nearTick <;> decide +kernel
  have h8 : cents (nearPrice 19 8 none) = 65657 := by apply nearTick <;> decide +kernel
  have h9 : cents (nearPrice 19 9 none) = 76928 := by apply nearTick <;> decide +kernel
  have h10 : cents (nearPrice 19 10 none) = 65759 := by apply nearTick <;> decide +kernel
  have h11 : cents (nearPrice 19 11 none) = 77030 := by apply nearTick <;> decide +kernel
  have h12 : cents (nearPrice 19 12 none) = 65861 := by apply nearTick <;> decide +kernel
  have h13 : cents (nearPrice 19 13 none) = 77132 := by apply nearTick <;> decide +kernel
  have h14 : cents (nearPrice 19 14 none) = 65963 := by apply nearTick <;> decide +kernel
  have h15 : cents (nearPrice 19 15 none) = 77234 := by apply nearTick <;> decide +kernel
  have h16 : cents (nearPrice 19 16 none) = 66065 := by apply nearTick <;> decide +kernel
  have h17 : cents (nearPrice 19 17 none) = 77335 := by apply nearTick <;> decide +kernel
  have h18 : cents (nearPrice 19 18 none) = 65997 := by apply nearTick <;> decide +kernel
  apply List.ext_getElem
  · decide +kernel
  · intro i ha hb
    have fi : i < 19 := by simpa [tape] using ha
    interval_cases i <;> simp [tape,tick,H19,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]
def H81 : List ℚ := [65249, 76520, 65351, 76622, 65453, 76724, 65555, 76826, 65657, 76928, 65759, 77030, 65861, 77132, 65963, 77234, 66065, 77336, 66167]
theorem actual81 : tape 81 18 none = H81 := by
  have h0 : cents (nearPrice 81 0 none) = 65249 := by apply nearTick <;> decide +kernel
  have h1 : cents (nearPrice 81 1 none) = 76520 := by apply nearTick <;> decide +kernel
  have h2 : cents (nearPrice 81 2 none) = 65351 := by apply nearTick <;> decide +kernel
  have h3 : cents (nearPrice 81 3 none) = 76622 := by apply nearTick <;> decide +kernel
  have h4 : cents (nearPrice 81 4 none) = 65453 := by apply nearTick <;> decide +kernel
  have h5 : cents (nearPrice 81 5 none) = 76724 := by apply nearTick <;> decide +kernel
  have h6 : cents (nearPrice 81 6 none) = 65555 := by apply nearTick <;> decide +kernel
  have h7 : cents (nearPrice 81 7 none) = 76826 := by apply nearTick <;> decide +kernel
  have h8 : cents (nearPrice 81 8 none) = 65657 := by apply nearTick <;> decide +kernel
  have h9 : cents (nearPrice 81 9 none) = 76928 := by apply nearTick <;> decide +kernel
  have h10 : cents (nearPrice 81 10 none) = 65759 := by apply nearTick <;> decide +kernel
  have h11 : cents (nearPrice 81 11 none) = 77030 := by apply nearTick <;> decide +kernel
  have h12 : cents (nearPrice 81 12 none) = 65861 := by apply nearTick <;> decide +kernel
  have h13 : cents (nearPrice 81 13 none) = 77132 := by apply nearTick <;> decide +kernel
  have h14 : cents (nearPrice 81 14 none) = 65963 := by apply nearTick <;> decide +kernel
  have h15 : cents (nearPrice 81 15 none) = 77234 := by apply nearTick <;> decide +kernel
  have h16 : cents (nearPrice 81 16 none) = 66065 := by apply nearTick <;> decide +kernel
  have h17 : cents (nearPrice 81 17 none) = 77336 := by apply nearTick <;> decide +kernel
  have h18 : cents (nearPrice 81 18 none) = 66167 := by apply nearTick <;> decide +kernel
  apply List.ext_getElem
  · decide +kernel
  · intro i ha hb
    have fi : i < 19 := by simpa [tape] using ha
    interval_cases i <;> simp [tape,tick,H81,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

structure ZoneView where
  start : Nat
  stop : Nat
  core : ℚ × ℚ
  hull : ℚ × ℚ
  deriving DecidableEq, Repr
def snap (h : List ℚ) := (frame? h).map fun f => (f.opened,f.stage.marks,
  f.stage.ledger.centers.map fun z => (⟨z.start,z.stop,(z.core.lo,z.core.hi),(z.zZone.hull.lo,z.zZone.hull.hi)⟩ : ZoneView))
/-- 两张不同报价的合约在同一实拍（18）各自形成两个中枢；并非因为分解未返回或只有一枢。
来源范围以下用右开段号；共同端点和各自数值均由固定原库分解生成。 -/
def receipt : Option (Option Nat × List Nat × List ZoneView) :=
  some (some 17,[0,9],[⟨0,9,(65351,76520),(65249,76928)⟩,
                       ⟨9,17,(65861,76928),(65759,77234)⟩])

theorem realTwo :
    snap (tape 19 18 none) = receipt ∧ snap (tape 81 18 none) = receipt ∧
    (tape 19 18 none)[18]? = some 65997 ∧ (tape 81 18 none)[18]? = some 66167 := by
  rw [actual19,actual81]
  decide +kernel

end
end FinTrend
