module
public import ExactReview
public import Short
public import SealFixtures
@[expose] public section
namespace Premises
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmTimelineBasics ChanTest.RhythmWitnesses
open ChanTest.RhythmTimelineWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
def points (d : Decomposition Nat) (w : StrengthJudge Nat) :=
  (List.range (d.steps.length+1)).filter fun k => firstPointAt d w .up k || firstPointAt d w .down k
theorem mem {d : Decomposition Nat} {w : StrengthJudge Nat} {k} (h : R.hit d w k) : k ∈ points d w := by
  rcases h with h|h
  all_goals have hb := Seal.bounded _ _ _ _ h; simp_all [points,Nat.lt_succ_iff]
theorem single : points buyDone j = [8] := by decide +kernel
theorem one (k : Nat) (h : R.hit buyDone j k) : k = 8 := by
  have hm := mem h; simpa [single] using hm
def apart := (W.two? (W.priceList false false false) 0 1).get (by decide)
theorem two : points apart j = [8,19] := by decide +kernel
theorem separated : NoOverlap apart j 19 := by
  intro a b s t hab _ ha hb e he
  have m (k) (u : Dir) (hh : firstPointAt apart j u k = true) : k = 8 ∨ k = 19 := by
    have hh' : R.hit apart j k := by cases u <;> simp_all [R.hit]
    have hm := mem hh'; simpa [two] using hm
  obtain h|h := m a s ha <;> obtain g|g := m b t hb <;> try omega
  subst a; subst b
  let q := (apart.reorigin? 8).get (by decide)
  have hq : apart.reorigin? 8 = some q := rfl
  have eqe := Option.some.inj (he.symm.trans hq)
  subst e
  cases s <;> decide +kernel
theorem change (s : Dir) : firstPointAt apart j s 8 = firstPointAt apart (fun d z i k => j d z i k && decide (k ≤ 7)) s 8 := by cases s <;> decide +kernel
theorem sameAnchor : rhythmAnchor? .latestActive buyDone j 13 = some 8 ∧
    rhythmAnchor? .latestActive buyDone j 14 = some 8 ∧
    rhythmTimeline? .latestActive buyDone j 13 = some .bottom ∧
    rhythmTimeline? .latestActive buyDone j 14 = some .middle := by decide +kernel
theorem q6 (p : AuditPolicy.Pol) (d : Decomposition Nat) (w : StrengthJudge Nat) (c : Nat) (hn : NoOverlap d w c) :
    AuditPolicy.readP p d w c = rhythmTimeline? .latestActive d w c :=
  (AuditPolicy.agreeDomain p d w c hn).trans (R.lineAgree _ _ _ hn)
end Premises
