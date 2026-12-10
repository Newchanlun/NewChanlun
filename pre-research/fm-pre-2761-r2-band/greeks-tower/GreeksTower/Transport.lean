import EndToEnd
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open ChanLab.Tower R2.CanonDeep R2.Vertices
namespace R2.SurfaceTowers
variable {A B : Type} [LinearOrder A] [LinearOrder B]
theorem stepMap (f:OrderEmb A B) (i:Nat) (a b:A):
  step i (f.apply a) (f.apply b) = Seg.mapEmb f (step i a b) := by
 have le:=f.le_iff a b
 have lt:f.apply a<f.apply b ↔ a<b:=lt_iff_not_ge.trans ((not_congr (f.le_iff b a)).trans lt_iff_not_ge.symm)
 rcases le_total a b with h|h
 · have hy:=le.mpr h
   simp [R2.Vertices.step,Seg.ofBounds,Seg.mapEmb,mapBarEmb,lt,min_eq_left h,max_eq_right h,min_eq_left hy,max_eq_right hy]
 · have hy:=(f.le_iff b a).mpr h
   simp [R2.Vertices.step,Seg.ofBounds,Seg.mapEmb,mapBarEmb,lt,min_eq_right h,max_eq_left h,min_eq_right hy,max_eq_left hy]
theorem segsMap (f:OrderEmb A B) {n:Nat} (xs:Fin (n+1)→A):
 rowSegs (fun t=>f.apply (xs t)) = (rowSegs xs).map (Seg.mapEmb f) := by
 apply List.ext_getElem (by simp [segLen])
 intro i hi hj
 let j:Fin n:=⟨i,by rwa [segLen] at hi⟩
 rw [List.getElem_map,segAt _ j,segAt _ j,stepMap]
theorem confGoMap (f:OrderEmb A B) (dir:CoarseDirPolicy) (k:Nat) (s:Stage A) (fuel:Nat):
 confirmedCutsGo rule dir k (mapStageEmb f s) fuel=confirmedCutsGo rule dir k s fuel:=by
 induction fuel generalizing k s with
 | zero => rfl
 | succ fuel ih =>
   unfold confirmedCutsGo
   have e : confirmedRow rule k (mapStageEmb f s).items=confirmedRow rule k s.items :=
    confirmedRow_carry_default_mapEmb k f s.items
   rw [e]
   cases confirmedRow rule k s.items with
   | nil => rfl
   | cons j js =>
     dsimp only [mapStageEmb]
     rw [show (⟨s.items.map (Seg.mapEmb f), s.raw⟩ : Stage B) = mapStageEmb f s from rfl,
       ascend_mapStageEmb]
     cases s.ascend dir ((0 :: j :: js).map fun idx => s.raw[idx]?.getD 0) with
     | none => rfl
     | some p =>
        simp only [Option.map_some]
        exact congrArg (_ :: ·) (ih (k + 1) p.2)
theorem confMap (dir:CoarseDirPolicy) (f:OrderEmb A B) (base:AltSeq A) :
 confirmedCuts rule dir (base.mapEmb f)=confirmedCuts rule dir base:=by
 unfold confirmedCuts
 have hstage : Stage.bottom (base.mapEmb f) = mapStageEmb f (Stage.bottom base) := by
    simp [Stage.bottom, AltSeq.mapEmb, mapStageEmb]
 rw [hstage]
 simp only [AltSeq.mapEmb, List.length_map]
 exact confGoMap f dir 0 _ _
#print axioms confMap
end R2.SurfaceTowers
