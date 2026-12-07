import Chan.Audit.Math.MainlinePenRefutations
import ChanTest.Fm10dBaseRegressions
import ChanTest.Fm10dBaseRegressionsB
import ChanTest.Closeout2321Regressions

open Chan.Audit.Math.MainlinePenRefutations
open Chan.Defs.Base

theorem eq_rawW7c_fm10d : rawW7c = ChanTest.Fm10dBaseRegressions.w7c := by decide
theorem eq_rawW7c_c2321 : rawW7c = ChanTest.Closeout2321Regressions.w7c := by decide
theorem eq_rawF6_fm10dB : rawF6 = ChanTest.Fm10dBaseRegressionsB.f6 := by decide
theorem eq_rawW8a_fm10d : rawW8a = ChanTest.Fm10dBaseRegressions.w8a := by decide
theorem eq_rawW8a_c2321 : rawW8a = ChanTest.Closeout2321Regressions.w8a := by decide
theorem eq_rawW8c_fm10dB : rawW8c = ChanTest.Fm10dBaseRegressionsB.w8c := by decide

theorem eq_exW7c_indexed : exW7c = ChanTest.Fm10dBaseRegressions.indexed rawW7c := by decide
theorem eq_exF6_indexed : exF6 = ChanTest.Fm10dBaseRegressions.indexed rawF6 := by decide
theorem eq_exW8a_indexed : exW8a = ChanTest.Fm10dBaseRegressions.indexed rawW8a := by decide
theorem eq_exW8c_indexed : exW8c = ChanTest.Fm10dBaseRegressions.indexed rawW8c := by decide

theorem len_checks :
    rawW7c.length = 13 ∧ exW7c.length = 13 ∧
    rawF6.length = 12 ∧ exF6.length = 12 ∧
    rawW8a.length = 2 ∧ exW8a.length = 2 ∧
    rawW8c.length = 4 ∧ exW8c.length = 4 := by decide

theorem fractal_center_checks :
    (scanLocalFractals exW7c).map LocalFractal.center = [1, 3, 7, 11] ∧
    (scanLocalFractals exF6).map LocalFractal.center = [1, 5, 9, 10] ∧
    (scanLocalFractals exW8a).map LocalFractal.center = [] ∧
    (penPivots oldPenRule exW8a .preferEarlier) = [] := by decide

#eval (scanLocalFractals exW7c).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
#eval (scanLocalFractals exF6).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
#eval (scanLocalFractals exW8c).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
#eval (penPivots oldPenRule exW8c .preferEarlier).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
