import ChanTest.Fm10bParity
open Chan.Defs.Alt ChanTest.Fm10bParity Chan.Audit.Separation.CenterChoice
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)} {m i : Nat}

example (r : CutRow xs m) (ha : Alternating xs) (hn : i+1 < m)
    (he : (r.cut (i+1) - r.cut i) % 2 = 0) : ¬ Alternating r.items := by
  intro hu
  have ho := (O1 r ha).mp hu i hn
  omega

