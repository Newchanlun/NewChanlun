import Probe
namespace Audit2555.Next
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Reachability Audit2555
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
universe u
private theorem win_ss_local {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ j ≤ xs.length := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields h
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

private def mkOsc4Decomp (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hz : (Center.window? ((t.stages?).get hs).2.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := ((t.stages?).get hs).2.items
  let z := (Center.window? xs 0 3).get hz
  have hw := win_ss_local (Option.get_mem hz)
  let led : StageLedger r 1 xs [0] := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := by simp
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc; simp at hc; subst hc
      exact ⟨hw.2.1.symm ▸ hw.2.2.2, hw.1.symm ▸ hw.2.1.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj; simp at hc hj; subst hc; subst hj
      exact Or.inl (Nat.zero_le _)
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0] then some (h1 ▸ h2 ▸ led) else none else none

def path : List Int := [40,28,36,22,25,20,38,26,34,28,32,18,24,16,21,13,19,15,18,11,14,10,22,0]
def base : AltSeq Int := ⟨Research2555.Cases.segsOfPath path, by decide⟩
def zig : Zigzag Int := ⟨base,by decide⟩
def row : CutChain base.items.length := ⟨[0,3,6,14,22],by decide,by decide,by decide⟩
def tower : LevelTower rCN_cb_may_t .firstSegment base := ⟨⟨[row],by decide⟩,by decide,by decide⟩
def d := (mkOsc4Decomp rCN_cb_may_t base tower (by decide) (by decide)).get (by decide)
theorem restore : base.items.length = 23 ∧ ValidDecomp tower = true ∧ IsCanonical tower = true ∧
  readOpen d 2 = some .down ∧ readClose d 2 = some .up ∧ readPrice d 2 = some .down ∧
  readOpen d 3 = some .down ∧ readClose d 3 = some .up ∧ readPrice d 3 = some .up ∧
  oscillationPoint_open d .up 3 = true ∧ isConfirmedOscillationBuy d 3 = false ∧
  confirmedOscBuyWith readOpen readClose d 3 = true ∧ confirmedOscBuyWith readOpen readPrice d 3 = true ∧
  confirmedOscBuyWith readPrice readPrice d 3 = true := by decide +kernel
#print axioms restore
end Audit2555.Next
