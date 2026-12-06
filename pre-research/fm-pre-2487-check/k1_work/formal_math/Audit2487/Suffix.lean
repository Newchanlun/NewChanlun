import ChanExplore.Leading2487.UpperAndCleanSplit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanExplore.Leading2487
namespace Audit2487
universe u
variable {P : Type u} [LinearOrder P]

def suffix (b : AltSeq P) (s : Nat) : AltSeq P := ⟨b.items.drop s,b.alternating.drop s⟩

def DRows (sub : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P) (rows : List (List Nat)) : Prop :=
  match firstSeedFrom b.items 0 with
  | none => rows = []
  | some s => ∃ t : LocalCanonicalDecomp (ruleA0 0 sub) dir (suffix b s),
      rows = t.val.cuts.map (List.map (s + ·))

theorem dUnique (sub : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P) :
    ∃! rows, DRows sub dir b rows := by
  unfold DRows
  cases firstSeedFrom b.items 0 with
  | none => exact ⟨[],rfl,fun _ h => h⟩
  | some s =>
    obtain ⟨t,h⟩ := localCanonical_sameLevel_zero_unique (dir := dir) (base := suffix b s) sub
    refine ⟨_,⟨t,rfl⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    exact congrArg (List.map (List.map (s + ·))) (h v).symm

theorem dNonempty (sub : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P)
    (rows : List (List Nat)) (h : DRows sub dir b rows) :
    rows ≠ [] ↔ (firstSeedFrom b.items 0).isSome = true := by
  unfold DRows at h
  cases hf : firstSeedFrom b.items 0 with
  | none => simp [hf] at h; simp [h]
  | some s =>
    rw [hf] at h
    obtain ⟨t,rfl⟩ := h
    have hs := (window3_isSome_iff_canSeed b.items s).mp (firstSeedFrom_info hf).2.1
    have hg : CanSeedCenter (suffix b s).items 0 = true := by
      simpa [CanSeedCenter,suffix,List.getElem?_drop,Nat.add_comm] using hs
    have hn := (ruleA0_zero_nonempty_iff sub t).mpr hg
    simpa using hn
end Audit2487
