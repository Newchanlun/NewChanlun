import ChanTest.Fm2555OscReachabilityWitnesses
open Chan.Defs Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555OscReachabilityWitnesses
set_option maxRecDepth 32768
private abbrev d := dCN_sd_may_t
example : d.ledger.completed.map (fun b => b.centers.length) = [1] := by decide +kernel
example : readClose d (100 - 1) = none := by decide +kernel
example (j : StrengthJudge Int) (s : Dir) :
    c9 d j s 100 = firstPoint_noConnDir d j s 100 := by
  apply c9_eq_c8
  intro b hb z p rest cl hz hc
  have hn : readClose d (100 - 1) = none := by decide +kernel
  rw [hn] at hc
  contradiction
