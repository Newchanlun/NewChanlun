module
public import NineBridge
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open Scratch.WF1M9Rev
universe u
variable {P : Type u} [LinearOrder P]

theorem checkRun {r : BlockRule.{u}} {d : CoarseDirPolicy} {k : Nat} {s : Stage P} {rows}
    (h : Run r d k s rows) : ∃ lv top, realize d s rows = some (lv,top) ∧
    (lv.zipIdx k).all (okR r) = true ∧ r.ends (k+lv.length) top.items [] 0 = [] := by
  induction h with
  | top he => exact ⟨[],_,rfl,rfl,he⟩
  | @next k s row tail lc up a c _ ih =>
    obtain ⟨lv,top,hr,hd,he⟩ := ih
    refine ⟨(s,lc)::lv,top,?_,?_,?_⟩
    · simp [realize,a,hr]
    · exact Bool.and_eq_true_iff.mpr ⟨c,hd⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he

theorem towerWitness (zz : Zigzag P) (p : PastPolicy) (dir : CoarseDirPolicy)
    (hl : zz.val.items.length=9) (w : (Center.window? zz.val.items 0 9).isSome=true)
    (h6 : CanSeedCenter zz.val.items 6=true) :
    ∃ t : LocalCanonicalDecomp (B p) dir zz.val, t.val.cuts = [[0,3,6,9],[0,9]] := by
  have hb := (bridgeRun zz p dir hl w h6).1
  obtain ⟨lv,top,hr,hd,he⟩ := checkRun hb
  let r0 : CutChain zz.val.items.length := ⟨[0,3,6,9],by decide,by decide,by rw [hl];decide⟩
  let r1 : CutChain zz.val.items.length := ⟨[0,9],by decide,by decide,by rw [hl];decide⟩
  have fit : Fit (List.range 10) [r0,r1] := .cons rfl (by change ∀ i ∈ [0,3,6,9], i ∈ List.range 10;decide) (.cons rfl (by change ∀ i ∈ [0,9], i ∈ [0,3,6,9];decide) .nil)
  let t : LevelTower (B p) dir zz.val := ⟨⟨[r0,r1],fit.nest⟩,fit.anch,by
    change (realize dir (Stage.bottom zz.val) [[0,3,6,9],[0,9]]).isSome=true; rw [hr];rfl⟩
  have hs : t.stages? = some (lv,top) := hr
  have hc : IsLocalCanonical t = true := by
    simp only [IsLocalCanonical,hs,Bool.and_eq_true_iff]
    exact ⟨hd,by simpa using he⟩
  exact ⟨⟨t,validDecomp_of_localCanonical t hc,hc⟩,rfl⟩
end Nine
