import Input
open QSC QCert Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path ChanLab.Base
namespace Multi
/-- Full signature of the same point-K pipeline on any linearly ordered prices. -/
def gener {I X : Type} [LinearOrder X] (ts : List I) (v : I → X) :=
  signature .main 0 (parsePens oldPenRule (klineNormalize Cases.pol (ts.map (SectorTree.pointBar v))))
theorem genMap {I X Y : Type} [LinearOrder X] [LinearOrder Y] (ts : List I) (v : I → X) (f : OrderEmb X Y) :
    gener ts (f.apply ∘ v) = gener ts v := by
  have e : ts.map (SectorTree.pointBar (f.apply ∘ v)) = (ts.map (SectorTree.pointBar v)).map (mapBarEmb f) := by
    rw [List.map_map]; rfl
  simp only [gener,e,parsePens_klineNormalize_mapEmb,signature_map]
theorem genSig (v : Tape) : sig v = gener times v := by
  unfold sig gener ChanLab.Fin.Xidx.pens
  rw [List.map_map]; rfl

def Weak {I X Y : Type} [LinearOrder X] [LinearOrder Y] (v : I → X) (u : I → Y) :=
  ∀ i j, v i ≤ v j ↔ u i ≤ u j
theorem congrSig {I X Y : Type} [LinearOrder X] [LinearOrder Y] (ts : List I) {v : I → X} {u : I → Y}
    (h : Weak v u) : gener ts v = gener ts u := by
  let T := {x : X // ∃ i, v i = x}
  let src : I → T := fun i => ⟨v i,i,rfl⟩
  let toX : OrderEmb T X := ⟨Subtype.val,fun _ _ => Iff.rfl⟩
  let idx : T → I := fun x => Classical.choose x.property
  have hx (x : T) : v (idx x)=x.val := Classical.choose_spec x.property
  let toY : OrderEmb T Y := ⟨fun x => u (idx x),fun a b => by
    change u (idx a) ≤ u (idx b) ↔ a.val ≤ b.val
    rw [← h, hx, hx]⟩
  have hy : toY.apply ∘ src = u := by
    funext i; apply le_antisymm
    · apply (h _ i).mp; rw [hx]
    · apply (h i _).mp; rw [hx]
  calc
    gener ts v = gener ts src := genMap ts src toX
    _ = gener ts (toY.apply ∘ src) := (genMap ts src toY).symm
    _ = gener ts u := by rw [hy]

theorem sigOfWeak {u v : Tape} (h : Weak u v) : sig u = sig v := by
  rw [genSig,genSig]; exact congrSig times h
theorem brOfSig {u v : Tape} (h : sig u = sig v) : br u = br v := by
  have e := congrArg (fun (s : Signature) => s.full.branch) h
  simpa only [sig,br,native_branch] using e
theorem scaled (v : Tape) (r : ℚ) (hr : 0<r) : sig (fun i => r*v i)=sig v :=
  sigOfWeak (fun _ _ => mul_le_mul_iff_of_pos_left hr)
theorem sameOracle {X Y : Type} [LinearOrder X] [LinearOrder Y] {u : Tick → X} {v : Tick → Y}
    (h : Weak u v) : oracle (SectorTree.pointBar u) = oracle (SectorTree.pointBar v) := by
  funext q; rcases q with ⟨s,op,i,j⟩
  have lt : u i < u j ↔ v i < v j := by rw [lt_iff_not_ge,lt_iff_not_ge,h]
  cases s <;> cases op <;> first | exact decide_eq_decide.mpr lt | exact decide_eq_decide.mpr (h i j)
end Multi
