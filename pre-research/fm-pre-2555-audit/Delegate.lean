import Probe
namespace Audit2555.Delegate
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Research2555 Research2555.Reachability
universe u
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
private theorem win_start_stop {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ j ≤ xs.length := by
  have hwf := win_fields h
  have hstart : z.start = s := by
    unfold Center.window? at h
    split at h
    · contradiction
    · cases hex : xs.extract s j with
      | nil => simp [hex] at h
      | cons a l1 =>
        cases l1 with
        | nil => simp [hex] at h
        | cons b l2 =>
          cases l2 with
          | nil => simp [hex] at h
          | cons c tail =>
            simp only [hex] at h
            split at h
            · split at h
              · simp at h; subst h; rfl
              · contradiction
            · contradiction
  have hstop : z.stop = j := by
    have hlen := congrArg List.length hwf.1
    simp only [List.extract, List.length_take, List.length_drop, Center.stop, hstart] at hlen ⊢
    omega
  exact ⟨hstart, hstop, hwf.1, hwf.2.2⟩

private def mkOscDecompCompleted (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 3).isSome = true)
    (hz : (Center.window? (((t.stages?).get hs).1[1]'hl).1.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  let z := (Center.window? xs 0 3).get hz
  have hw := win_start_stop (Option.get_mem hz)
  have hzs : z.start = 0 := hw.1
  have hzst : z.stop = 3 := hw.2.1
  have hxs3 : 3 ≤ xs.length := hw.2.2.2
  let f : Finished xs := {
    first := 0
    stop := 3
    bounded := ⟨by omega, hxs3⟩
    centers := [z]
    inside := by
      intro c hc; simp at hc; subst hc
      exact ⟨by omega, by omega, hzs.symm ▸ hzst.symm ▸ hw.2.2.1⟩
    ordered := by simp
    accounted := by
      intro i _ _ hi3 _
      simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
      omega
  }
  let led : StageLedger r 1 xs [0, 3] := {
    validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by
      intro p hp
      have heq : p = ((0, 3), 0) := by simpa using hp
      subst heq; simpa using hleg
    completed := [f]
    aligned := by simp [f]
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc; simp at hc; subst hc
      exact ⟨hzst.symm ▸ hxs3, hzs.symm ▸ hzst.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj; simp at hc hj; subst hc
      rcases hj with rfl | rfl
      · exact Or.inl (Nat.zero_le _)
      · exact Or.inr (by omega)
    accounts := by
      intro b hb; simp at hb; subst hb
      simp [f, hzst]
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0, 3] then some (h1 ▸ h2 ▸ led) else none else none


def r : BlockRule.{0} := sameLevelSearchLeadRule 1 rCN_cb_may_t
def row1 : CutChain baseCB.items.length := ⟨[0,10],by decide,by decide,by decide⟩
def tower : LevelTower r .firstSegment baseCB := ⟨⟨[rowCB,row1],by decide⟩,by decide,by decide⟩
def d := (mkOscDecompCompleted r baseCB tower (by decide) (by decide) (by decide) (by decide)).get (by decide)
theorem concrete : ValidDecomp tower = true ∧ IsCanonical tower = true ∧
 oscillationPoint_open d .up 3 = false ∧ oscillationPoint_close d .up 3 = true ∧
 oscillationPoint_price d .up 3 = true := by decide +kernel
#print axioms concrete
end Audit2555.Delegate
