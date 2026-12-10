import Universal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws R2.CanonDeep ChanLab.Tower

namespace FinOF1.Reclock
variable (f : ℕ ↪o ℕ) {P:Type} [LinearOrder P]
def stamp (s:Span) : Span := ⟨f s.first, f s.last, f.monotone s.ordered⟩
def ms (s:Seg P) := {s with source:=stamp f s.source}
theorem msinj : Function.Injective (ms (P:=P) f) := by
  rintro ⟨ad,ar,⟨af,al,_⟩,ax,ay,_,_⟩ ⟨bd,br,⟨bf,bl,_⟩,bx,by',_,_⟩ h
  simp only [ms,stamp,Seg.mk.injEq,Span.mk.injEq,EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩ := h
  rfl
def mc (z:Center P) : Center P :=
  ⟨z.start,ms f z.a,ms f z.b,ms f z.c,z.more.map (ms f),z.seed,by
    intro s hm; obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hm; exact z.extension a ha⟩
theorem mcCov (z:Center P) : (mc f z).cover=z.cover.map (ms f) := rfl
theorem mcStop (z:Center P) : (mc f z).stop=z.stop := by simp [stop,cover,mc]
theorem winMs (xs:List (Seg P)) (i j:Nat) :
   Center.window? (xs.map (ms f)) i j = (Center.window? xs i j).map (mc f) := by
  unfold Center.window?; simp only [List.length_map,extract_map]; split <;> try rfl
  rcases hx:xs.extract i j with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> try rfl
  simp only [List.map_cons]; by_cases hs:(seedBounds a b c).1≤(seedBounds a b c).2
  · simp only [show seedBounds (ms f a) (ms f b) (ms f c)=seedBounds a b c from rfl,hs,↓reduceDIte]
    have he : (∀ s∈t.map (ms f),overlaps ⟨_,_,hs⟩ s.range) ↔ ∀ s∈t,overlaps ⟨_,_,hs⟩ s.range := by
      simp [ms]
    by_cases hy:∀ s∈t,overlaps ⟨_,_,hs⟩ s.range
    · rw [dite_eq_left (he.mpr hy),dite_eq_left hy];rfl
    · rw [dite_eq_right (he.not.mpr hy),dite_eq_right hy];rfl
  · simp only [show seedBounds (ms f a) (ms f b) (ms f c)=seedBounds a b c from rfl,hs,↓reduceDIte];rfl
theorem extMs (xs:List (Seg P)) (i:Nat) :
    extRun (xs.map (ms f)) i=extRun xs i := by
  unfold extRun; rw [drop_map]
  rcases hx:xs.drop i with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> try rfl
  simp only [List.map_cons, show seedBounds (ms f a) (ms f b) (ms f c)=seedBounds a b c from rfl]
  split <;> try rfl
  rename_i hs
  generalize (⟨_,_,hs⟩:Bar P)=core
  clear hx
  induction t with
  | nil=>rfl
  | cons s ss ih=>
    simp only [List.map_cons,List.takeWhile_cons,show (ms f s).range=s.range from rfl]
    split <;> simp only [List.length_cons] at *; omega
theorem seedMs (xs:List (Seg P)) (i:Nat) :
    firstSeedFrom (xs.map (ms f)) i=firstSeedFrom xs i := by simp [firstSeedFrom,winMs]
theorem boundMs (bd:Nat) (xs:List (Seg P)) :
    blockExtWithin bd (xs.map (ms f))=blockExtWithin bd xs := by simp [blockExtWithin,extMs]
theorem coarseMs (xs:List (Seg P)) (i j:Nat) (d:CoarseDirPolicy) :
    (BlockRule.coarsen (xs.map (ms f)) i j d).map Seg.range =
    (BlockRule.coarsen xs i j d).map Seg.range := by
  unfold BlockRule.coarsen; simp only [List.length_map,extract_map]
  split <;> try rfl
  rcases xs.extract i j with _|⟨a,t⟩ <;> try rfl
  simp [List.map_map,Function.comp_def,ms]
theorem nineMs (xs:List (Seg P)) (i:Nat) : nineAt (xs.map (ms f)) i = nineAt xs i := by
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
  rw [form,form,winMs,Option.isSome_map,coarseMs f xs i (i+3) .firstSegment,coarseMs f xs (i+3) (i+6) .firstSegment,coarseMs f xs (i+6) (i+9) .firstSegment]
theorem zoneMs (z:Center P) : (mc f z).zZone=z.zZone := by
  have hz : (mc f z).zSegs=z.zSegs.map (ms f) := by
    unfold zSegs; rw [mcCov,List.filter_map]; rfl
  unfold zZone; rw [hz,List.foldl_map]; rfl
theorem expMs (z v:Center P) : expandsWith (mc f z) (mc f v)=expandsWith z v := by simp [expandsWith,zoneMs]
theorem tsMs (z:Center P) (d:Dir) (xs:List (Seg P)) (j:Nat) :
  (mc f z).thirdShapeAt d (xs.map (ms f)) j=z.thirdShapeAt d xs j := by
  unfold thirdShapeAt
  rw [mcStop,mcCov,extract_map]
  simp only [List.getElem?_map]
  have heq (u v:List (Seg P)) : u.map (ms f) = v.map (ms f) ↔ u=v := (List.map_injective_iff.mpr (msinj (P:=P) f)).eq_iff
  simp only [show (mc f z).start=z.start from rfl,heq]
  cases xs[j]? <;> cases xs[j+1]? <;> cases d <;> rfl
theorem shMs (z:Center P) (d:Dir) (xs:List (Seg P)) :
  (mc f z).firstShapeIndex? d (xs.map (ms f))=z.firstShapeIndex? d xs := by unfold firstShapeIndex?; rw [mcStop]; congr 1; funext x; exact tsMs f _ _ _ _
theorem thMs (z:Center P) (d:Dir) (xs:List (Seg P)) (j:Nat) :
  (mc f z).thirdAt d (xs.map (ms f)) j=z.thirdAt d xs j := by unfold thirdAt; rw [shMs f]; rfl
theorem depMs (z:Center P) (d:Dir) (xs:List (Seg P)) :
  (mc f z).departureIndex? d (xs.map (ms f))=z.departureIndex? d xs := by unfold departureIndex?; rw [mcStop]; congr 1; funext x; exact thMs f _ _ _ _


theorem earlyMs (xs:List (Seg P)) (seed j:Nat) :
 earlyTimingPullback (xs.map (ms f)) seed j=earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback; dsimp only; rw [take_map]
  congr 1; funext extra; rw [winMs]
  cases hw:Center.window? (xs.take j) seed (seed+3+extra) with
  | none=>rfl
  | some z=>
    simp only [Option.map_some,depMs f,seedMs]
    cases (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)).bind
      (fun x => firstSeedFrom (xs.take j) (x+1)) with
    | none=>rfl
    | some n=>simp only [Option.any_some,winMs]; cases Center.window? (xs.take j) n j <;> simp [mcCov,expMs]
theorem endMs (xs:List (Seg P)) (a:Nat) :
 nineEnd? prm (xs.map (ms f)) a=nineEnd? prm xs a := by unfold nineEnd?;rw [nineMs]
theorem classMs (xs:List (Seg P)) (past:List Nat) (i j:Nat) :
 carryClass prm (xs.map (ms f)) past i j=carryClass prm xs past i j := by
  unfold carryClass; simp only [seedEq,seedMs,Option.bind_eq_bind,List.length_map]
  cases hs:firstSeedFrom xs i with
  | none=>rfl
  | some a=>
    simp only [Option.bind_some,winMs,Option.isSome_map,endMs,earlyMs f,extract_map,boundMs,List.getElem?_map]
    cases Center.window? xs a j <;> cases xs[j]? <;> rfl
theorem scoreMs (xs:List (Seg P)) (past:List Nat) (i j:Nat) :
 carryScore prm (xs.map (ms f)) past i j=carryScore prm xs past i j := by simp only [carryScore,classMs f]
end FinOF1.Reclock
