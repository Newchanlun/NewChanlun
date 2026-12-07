import Chan.Defs.Alt.Zigzag
import Chan.Defs.Order.IntervalAlg
open Chan.Defs.Order Chan.Defs.Alt
namespace FM15BReview
def step (d : Dir) (l h x y : Nat)
    (hx : l ≤ x ∧ x ≤ h := by decide) (hy : l ≤ y ∧ y ≤ h := by decide) : Seg Nat :=
  ⟨d, ⟨l, h, hx.1.trans hx.2⟩, ⟨0, 0, by decide⟩, x, y, hx, hy⟩

-- 原式可以靠三个单点段满足。真实端点全是极值，两个接缝均断开。
example :
    let a := step .up 0 0 0 0
    let b := step .down 1 1 1 1
    let c := step .up 0 0 0 0
    a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range] ∧
    a.exit ≠ b.entry ∧ b.exit ≠ c.entry ∧ a.entry = a.range.lo ∧ c.exit = c.range.hi ∧
    [a,b,c].IsChain (fun x y => x.dir ≠ y.dir) := by decide

theorem nonzigzag_endpoint_criterion_fails :
    ∃ (s : AltSeq Nat) (a b c : Seg Nat),
      s.items = [a,b,c] ∧ a.dir = .up ∧
      a.exit = b.entry ∧ b.exit = c.entry ∧
      a.entry < a.exit ∧ b.exit < b.entry ∧ c.entry < c.exit ∧
      a.range.lo < a.entry ∧ a.entry < a.range.hi ∧
      (a.zigEnd ≠ b.zigStart ∨ b.zigEnd ≠ c.zigStart) ∧
      overlapsList a.range [b.range,c.range] ∧ c.exit < a.entry := by
  let a := step .up 1 3 2 3
  let b := step .down 0 4 3 0
  let c := step .up 0 1 0 1
  exact ⟨⟨[a,b,c], by decide⟩, a, b, c, by decide⟩
end FM15BReview

