import ChanTest.Fm2597AuditCandidatesWitnesses
import Chan.Proofs.SymmetryBasics
open Chan.Defs Chan.Defs.Path Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal
open Chan.Proofs.SecondPointCandidatesDefs
open ChanTest.Fm2597SmallToBigWitnesses ChanTest.Fm2597CasesAndReachWitnesses
open ChanTest.Fm2597AuditCandidatesWitnesses

example {P : Type u} [LinearOrder P] (a b : Bar P) :
    gapUp (dualBar a) (dualBar b) ↔ gapDown a b :=
  Chan.Proofs.SymmetryBasics.dualBar_gapUp a b
example {P : Type u} [LinearOrder P] (a b : Bar P) :
    gapDown (dualBar a) (dualBar b) ↔ gapUp a b :=
  Chan.Proofs.SymmetryBasics.dualBar_gapDown a b

example : gTwo.origin = 0 ∧
    secondStrengthCore cfgC5a gTwo alwaysFalseJudge alwaysFalseConsol none .down 3 = none := by decide +kernel
example : firstPoint dT5 (fun _ _ _ _ => true) .up 8 = true ∧
    secondStrengthCore cfgC5a dT5 (fun _ _ _ _ => true) (fun _ _ _ _ => true) none .up 10 = some .weak := by decide +kernel
example : secondStrengthCore cfgC6 dT3 alwaysFalseJudge alwaysFalseConsol none .down 6 = some .intermediate ∧
    secondStrengthWith cfgC2b dT3 alwaysFalseJudge alwaysFalseConsol none (some dynCtxT3) .down 6 = none := by decide +kernel

example :
    let d := blank [gPrev, gapReb, nextSellB] 0 1 (by decide)
    fromLeave 0 d .down 3 = true ∧
    secondStrengthCore cfgC5a d alwaysFalseJudge alwaysFalseConsol none .down 3 = some .intermediate := by decide +kernel
example :
    let d := justOrigin dShortC5aVsC6 0 (by decide)
    d.origin ≠ 3 - 2 ∧ secondStrengthCore cfgC5a d alwaysFalseJudge alwaysFalseConsol none .down 3 = none := by decide +kernel
