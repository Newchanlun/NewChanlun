import ScoreShift
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws
namespace R2.CanonDeep
variable {P:Type} [LinearOrder P]
def stamp (k h:Nat) (s:Span) : Span := ⟨(k+s.first)*h,(k+s.last)*h,Nat.mul_le_mul_right _ (Nat.add_le_add_left s.ordered _)⟩
def ms (k h:Nat) (s:Seg P) := {s with source:=stamp k h s.source}
theorem msinj (k:Nat) {h:Nat} (hh:0<h) : Function.Injective (ms (P:=P) k h) := by
  intro a b hab
  rcases a with ⟨ad,ar,⟨af,at₁,_⟩,ax,ay,_,_⟩
  rcases b with ⟨bd,br,⟨bf,bt,_⟩,bx,b_y,_,_⟩
  simp only [ms,stamp,Seg.mk.injEq,Span.mk.injEq,Nat.mul_left_inj (by omega : h≠0),Nat.add_right_inj] at hab
  obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩:=hab; rfl
def mc (k h:Nat) (z:Center P) : Center P :=
  ⟨z.start,ms k h z.a,ms k h z.b,ms k h z.c,z.more.map (ms k h),z.seed,by
    intro s hm; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hm; exact z.extension a ha⟩
theorem mcCov (k h:Nat) (z:Center P) : (mc k h z).cover=z.cover.map (ms k h) := rfl
theorem mcStop (k h:Nat) (z:Center P) : (mc k h z).stop=z.stop := by simp [stop,cover,mc]
theorem winMs (k h:Nat) (xs:List (Seg P)) (i j:Nat) :
   Center.window? (xs.map (ms k h)) i j = (Center.window? xs i j).map (mc k h) := by
  unfold Center.window?; simp only [List.length_map,extract_map]; split <;> try rfl
  rcases hx:xs.extract i j with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> try rfl
  simp only [List.map_cons]; by_cases hs:(seedBounds a b c).1≤(seedBounds a b c).2
  · simp only [show seedBounds (ms k h a) (ms k h b) (ms k h c)=seedBounds a b c from rfl,hs,↓reduceDIte]
    have he : (∀ s∈t.map (ms k h),overlaps ⟨_,_,hs⟩ s.range) ↔ ∀ s∈t,overlaps ⟨_,_,hs⟩ s.range := by
      simp [ms]
    by_cases hy:∀ s∈t,overlaps ⟨_,_,hs⟩ s.range
    · rw [dite_eq_left (he.mpr hy),dite_eq_left hy];rfl
    · rw [dite_eq_right (he.not.mpr hy),dite_eq_right hy];rfl
  · simp only [show seedBounds (ms k h a) (ms k h b) (ms k h c)=seedBounds a b c from rfl,hs,↓reduceDIte];rfl
theorem extMs (k h:Nat) (xs:List (Seg P)) (i:Nat) :
    extRun (xs.map (ms k h)) i=extRun xs i := by
  unfold extRun; rw [drop_map]
  rcases hx:xs.drop i with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> try rfl
  simp only [List.map_cons, show seedBounds (ms k h a) (ms k h b) (ms k h c)=seedBounds a b c from rfl]
  split <;> try rfl
  rename_i hs
  generalize (⟨_,_,hs⟩:Bar P)=core
  clear hx
  induction t with
  | nil=>rfl
  | cons s ss ih=>
    simp only [List.map_cons,List.takeWhile_cons,show (ms k h s).range=s.range from rfl]
    split <;> simp only [List.length_cons] at *; omega
theorem seedMs (k h:Nat) (xs:List (Seg P)) (i:Nat) :
    firstSeedFrom (xs.map (ms k h)) i=firstSeedFrom xs i := by simp [firstSeedFrom,winMs]
theorem boundMs (k h bd:Nat) (xs:List (Seg P)) :
    blockExtWithin bd (xs.map (ms k h))=blockExtWithin bd xs := by simp [blockExtWithin,extMs]
theorem coarseMs (k h:Nat) (xs:List (Seg P)) (i j:Nat) (d:CoarseDirPolicy) :
    (BlockRule.coarsen (xs.map (ms k h)) i j d).map Seg.range =
    (BlockRule.coarsen xs i j d).map Seg.range := by
  unfold BlockRule.coarsen; simp only [List.length_map,extract_map]
  split <;> try rfl
  rcases xs.extract i j with _|⟨a,t⟩ <;> try rfl
  simp [List.map_map,Function.comp_def,ms]
theorem nineMs (k h:Nat) (xs:List (Seg P)) (i:Nat) : nineAt (xs.map (ms k h)) i = nineAt xs i := by
  let ov (a b c:Option (Bar P)) := match a,b,c with
    | some x,some y,some z=>decide (overlapsList x [y,z])
    | _,_,_=>false
  have form (ys:List (Seg P)) : nineAt ys i = (
      (Center.window? ys i (i+9)).isSome &&
      ov ((BlockRule.coarsen ys i (i+3) .firstSegment).map Seg.range)
         ((BlockRule.coarsen ys (i+3) (i+6) .firstSegment).map Seg.range)
         ((BlockRule.coarsen ys (i+6) (i+9) .firstSegment).map Seg.range)) := by
    unfold nineAt; dsimp only; cases BlockRule.coarsen ys i (i+3) .firstSegment <;>
      cases BlockRule.coarsen ys (i+3) (i+6) .firstSegment <;>
      cases BlockRule.coarsen ys (i+6) (i+9) .firstSegment <;> rfl
  rw [form,form,winMs,Option.isSome_map,coarseMs k h xs i (i+3) .firstSegment,coarseMs k h xs (i+3) (i+6) .firstSegment,coarseMs k h xs (i+6) (i+9) .firstSegment]
theorem zoneMs (k h:Nat) (z:Center P) : (mc k h z).zZone=z.zZone := by
  have hz : (mc k h z).zSegs=z.zSegs.map (ms k h) := by
    unfold zSegs; rw [mcCov,List.filter_map]; rfl
  unfold zZone; rw [hz,List.foldl_map]; rfl
theorem expMs (k h:Nat) (z v:Center P) : expandsWith (mc k h z) (mc k h v)=expandsWith z v := by simp [expandsWith,zoneMs]
theorem tsMs (k h:Nat) (hh:0<h) (z:Center P) (d:Dir) (xs:List (Seg P)) (j:Nat) :
  (mc k h z).thirdShapeAt d (xs.map (ms k h)) j=z.thirdShapeAt d xs j := by
  unfold thirdShapeAt
  rw [mcStop,mcCov,extract_map]
  simp only [List.getElem?_map]
  have heq (u v:List (Seg P)) : u.map (ms k h) = v.map (ms k h) ↔ u=v := (List.map_injective_iff.mpr (msinj (P:=P) k hh)).eq_iff
  simp only [show (mc k h z).start=z.start from rfl,heq]
  cases xs[j]? <;> cases xs[j+1]? <;> cases d <;> rfl
theorem shMs (k h:Nat) (hh:0<h) (z:Center P) (d:Dir) (xs:List (Seg P)) :
  (mc k h z).firstShapeIndex? d (xs.map (ms k h))=z.firstShapeIndex? d xs := by unfold firstShapeIndex?; rw [mcStop]; congr 1; funext x; exact tsMs _ _ hh _ _ _ _
theorem thMs (k h:Nat) (hh:0<h) (z:Center P) (d:Dir) (xs:List (Seg P)) (j:Nat) :
  (mc k h z).thirdAt d (xs.map (ms k h)) j=z.thirdAt d xs j := by unfold thirdAt; rw [shMs _ _ hh]; rfl
theorem depMs (k h:Nat) (hh:0<h) (z:Center P) (d:Dir) (xs:List (Seg P)) :
  (mc k h z).departureIndex? d (xs.map (ms k h))=z.departureIndex? d xs := by unfold departureIndex?; rw [mcStop]; congr 1; funext x; exact thMs _ _ hh _ _ _ _
end R2.CanonDeep
