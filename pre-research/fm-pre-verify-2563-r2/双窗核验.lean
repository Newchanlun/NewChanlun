import ChanTest.Closeout2322Regressions
open Chan.Defs.Dynamics ChanTest.Closeout2322Regressions
example : (ConsolDivEntry witnessRule (oneFrame w13aH w13aAFrame) 0 0 w13aH .up (std 0 1 4 5 (by decide) (by decide) (by decide)) .strict,
  ConsolDivRepeat witnessRule (oneFrame w13aH w13aAFrame) 0 0 w13aH .up (std 0 1 4 5 (by decide) (by decide) (by decide)) .strict,
  ConsolDiv witnessRule (oneFrame w13aH w13aAFrame) 0 0 w13aH .up (std 0 1 4 5 (by decide) (by decide) (by decide)) .strict) = (true, false, true) := by decide +kernel
example : (ConsolDivEntry witnessRule (oneFrame w13bH w13bAFrame) 0 0 w13bH .up (std 2 3 4 5 (by decide) (by decide) (by decide)) .strict,
  ConsolDivRepeat witnessRule (oneFrame w13bH w13bAFrame) 0 0 w13bH .up (std 2 3 4 5 (by decide) (by decide) (by decide)) .strict,
  ConsolDiv witnessRule (oneFrame w13bH w13bAFrame) 0 0 w13bH .up (std 2 3 4 5 (by decide) (by decide) (by decide)) .strict) = (false, true, true) := by decide +kernel
