import ChanExplore.Step2477.Witnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Step2477 Chan.Proofs.Fm10bExpandBranch
theorem audit_not_trunk_prop1_C1 :
    ¬ Prop1_ConsecutiveCenters (fun xs seed req => scanHitCand? .fromStop .current false xs seed req) := by
  intro h
  let xs := w_skipStrict_all4
  let hit := (scanHitCand? .fromStop .current false xs 0 false).get (by decide +kernel)
  have hh : scanHitCand? .fromStop .current false xs 0 false = some hit := by simp [hit]
  have hb : hit.branch = CloseBranch.viaExpand := by decide +kernel
  have hs : hit.z.stop = 3 := by decide +kernel
  have hn : firstSeedFrom xs (hit.k+1) = some 6 := by decide +kernel
  have f := h xs 0 hit hh hb 6 hn 3 (by omega) (by decide)
  have t : (Center.window? xs 3 6).isNone = false := by decide +kernel
  exact Bool.noConfusion (f.symm.trans t)
#print axioms audit_not_trunk_prop1_C1
theorem audit_not_trunk_prop1_C13 :
    ¬ Prop1_ConsecutiveCenters (fun xs seed req => scanHitCand? .fromStop .current true xs seed req) := by
  intro h
  let xs := w_skipStrict_all4
  let hit := (scanHitCand? .fromStop .current true xs 0 false).get (by decide +kernel)
  have hh : scanHitCand? .fromStop .current true xs 0 false = some hit := by simp [hit]
  have hb : hit.branch = CloseBranch.viaExpand := by decide +kernel
  have hs : hit.z.stop = 3 := by decide +kernel
  have hn : firstSeedFrom xs (hit.k+1) = some 6 := by decide +kernel
  have f := h xs 0 hit hh hb 6 hn 3 (by omega) (by decide)
  have t : (Center.window? xs 3 6).isNone = false := by decide +kernel
  exact Bool.noConfusion (f.symm.trans t)
#print axioms audit_not_trunk_prop1_C13
