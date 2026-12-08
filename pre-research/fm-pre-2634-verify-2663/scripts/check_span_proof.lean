import ChanLabTools.SmallModel
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level

set_option autoImplicit false

section SpanIndependence
variable {P : Type _} [LinearOrder P]

/-- For any `xs` with `i + w ≤ xs.length` and any suffix `tail`, replacing segments after `i + w` leaves `xs.take (i + w)` identical. -/
theorem take_replace_suffix (xs tail : List (Seg P)) (i w : Nat) (h : i + w ≤ xs.length) :
    (xs.take (i + w) ++ tail).take (i + w) = xs.take (i + w) := by
  rw [List.take_append_of_le_length]
  · exact List.take_take.trans (by simp)
  · rw [List.length_take]; omega

theorem breakN_suffix_independent (xs tail : List (Seg P)) (i w n : Nat) (d : Dir)
    (h : i + w ≤ xs.length) :
    (match Center.window? ((xs.take (i + w) ++ tail).take (i + w)) i (i + n) with
      | some z => (z.departureIndex? d ((xs.take (i + w) ++ tail).take (i + w))).isSome = true
      | none => False) ↔
    (match Center.window? (xs.take (i + w)) i (i + n) with
      | some z => (z.departureIndex? d (xs.take (i + w))).isSome = true
      | none => False) := by
  rw [take_replace_suffix xs tail i w h]

theorem breakW_suffix_independent (xs tail : List (Seg P)) (i w : Nat) (d : Dir)
    (h : i + w ≤ xs.length) :
    (match Center.window? ((xs.take (i + w) ++ tail).take (i + w)) i
        (i + extRun ((xs.take (i + w) ++ tail).take (i + w)) i) with
      | some z => (z.departureIndex? d ((xs.take (i + w) ++ tail).take (i + w))).isSome = true
      | none => False) ↔
    (match Center.window? (xs.take (i + w)) i (i + extRun (xs.take (i + w)) i) with
      | some z => (z.departureIndex? d (xs.take (i + w))).isSome = true
      | none => False) := by
  rw [take_replace_suffix xs tail i w h]

end SpanIndependence
