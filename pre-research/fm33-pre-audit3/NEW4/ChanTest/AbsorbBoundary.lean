import ChanExplore.AbsorbProof
import ChanTest.ClosedFixtures

namespace FM33.Absorb
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 分别检查实际原观察器、原闭式、约化主线、共端、几何和无并列。 -/
def inspect (prices : List Int) :=
  match FM33.Eval.fromDir .down prices with
  | [] => none
  | f::xs => do
    let c ← reduce .up f xs
    let tip := f.start.pivot.extreme
    let base := f.stop.pivot.extreme
    return (observeBreakFractal .up .noGap tip base 1 [elem f 0] [] false false xs,
      fracIdx .up tip base 1 xs, mainIdx .up tip c.head.stop.pivot.extreme 1 (xs.drop c.extra),
      decide ((f::xs).IsChain (fun (a b : Pen Int) => a.stop.pivot = b.start.pivot)),
      (f::xs).all (fun (p : Pen Int) => decide (p.dir = Dir.up) || !advances .up p.start.pivot.extreme p.stop.pivot.extreme),
      xs.all (fun (p : Pen Int) => decide (p.dir = Dir.up) || decide (p.start.pivot.extreme ≠ tip)))

theorem tied_three : inspect [2,1,2,0] = some (none,none,some 2,true,true,false) := by decide
#print axioms tied_three

theorem skew_three : inspect [4,2,1,3] = some (some .noGap,none,none,true,false,true) := by decide
#print axioms skew_three

/-- 只剩至多一笔时，它若存在只能与 d 同向，两观察器及两闭式均不能确认。 -/
theorem short_impossible {P : Type _} [LinearOrder P] (d : Dir) (f : Pen P) (xs : List (Pen P))
    (ch : (f::xs).IsChain links) (hr : f.dir ≠ d) (h : xs.length ≤ 1) :
    let tip := f.start.pivot.extreme; let b := f.stop.pivot.extreme
    fracIdx d tip b 1 xs = none ∧ mainIdx d tip b 1 xs = none ∧
    observeBreakFractal d .noGap tip b 1 [elem f 0] [] false false xs = none := by
  cases xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons s rest =>
    obtain rfl : rest = [] := by simpa using h
    have sd := other_dir (dir_next (List.isChain_cons_cons.mp ch).1) hr
    simp [fracIdx,mainIdx,observeBreakFractal,sd]
#print axioms short_impossible
end FM33.Absorb
