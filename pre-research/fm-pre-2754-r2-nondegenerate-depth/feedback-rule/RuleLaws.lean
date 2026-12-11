import RuleSymmetries
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path ChanLab.Tower ChanLab.Signal
open Chan.Proofs.InterfaceLaws R2.Interval R2.Directional R2.Feedback
namespace R2.RuleView
universe u
variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

def summary (p : CenterPolicy) (xs : List (Seg P)) (a b : Nat) : List Nat :=
  if a<b ∧ b≤xs.length then
    if (sameTrend xs a b).isSome || (search xs a b .consolidation).isSome then [b]
    else let zs:=greedyCenters p xs a b
         if zs.isEmpty then [] else zs.dropLast.map Center.stop ++ [b]
  else []

def picked {xs : List (Seg P)} (o : Option (Choice xs)) := o.toList.flatMap fun q=>q.parts.map Finished.stop

theorem summary_spec (p : CenterPolicy) (xs : List (Seg P)) (a b : Nat) :
    picked (choose p xs a b)=summary p xs a b := by
  unfold choose summary
  split
  · rename_i hv
    cases h : sameTrend xs a b with
    | some f =>
      have hb : f.stop=b := by
        unfold sameTrend at h
        cases t : target xs a b with
        | none=>simp [t] at h
        | some k=>simp only [t,Option.bind_some] at h;exact (search_sound h).2.1
      simp [picked,hb]
    | none =>
      cases hc : search xs a b .consolidation with
      | some f=>simp [picked,(search_sound hc).2.1]
      | none =>
        let f := mkFinished p xs a b hv
        change picked (if f.centers.isEmpty then none else some ⟨.split,atoms f⟩) = _
        change picked _ = (if false || false then [b] else if f.centers.isEmpty then [] else _)
        cases he : f.centers.isEmpty with
        | true=>rfl
        | false=>
          simp only [Bool.false_or,Bool.false_eq_true,ite_false,picked,Option.toList_some,
            List.flatMap_cons,List.flatMap_nil,List.append_nil]
          exact (atoms_spec f (List.isEmpty_eq_false_iff.mp he)).2.2
  · rfl

theorem blockView (p : CenterPolicy) (xs : List (Seg P)) (a b : Nat) :
    ends [mark p xs a b] = summary p (xs.take b) a b := by
  rw [←summary_spec]
  unfold mark readBlock
  cases choose p (xs.take b) a b with
  | none=>rfl
  | some q=>simp [ends,picked,List.map_map,Function.comp_def,view]

theorem summary_covariant (r : Recode P Q) (p : CenterPolicy) (xs : List (Seg P)) (a b : Nat) :
    summary p (xs.map r.s) a b=summary p xs a b := by
  have co := probe_covariant r xs a b .consolidation
  rw [r.con] at co
  have matchE : (sameTrend (xs.map r.s) a b).isSome = (sameTrend xs a b).isSome := by
    unfold sameTrend;rw [r.net]
    cases t : target xs a b with
    | none=>rfl
    | some k=>exact probe_covariant r xs a b k
  unfold summary
  simp only [List.length_map,matchE,co,r.greedy,List.isEmpty_map,←List.map_dropLast,List.map_map]
  have e : Center.stop ∘ r.c = Center.stop := funext r.stop
  rw [e]

theorem covariant (r : Recode P Q) (p : CenterPolicy) (k : Nat) (xs : List (Seg P)) :
    row p k (xs.map r.s) = row p k xs := by
  have walk (cs : List Nat) (a : Nat) :
      ends (readPairs p (xs.map r.s) a cs)=ends (readPairs p xs a cs) := by
    induction cs generalizing a with
    | nil=>rfl
    | cons b cs ih=>
      have block := summary_covariant r p (xs.take b) a b
      rw [List.map_take] at block
      rw [←blockView,←blockView] at block
      simpa only [ends,readPairs,List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        congrArg₂ (fun (x y : List Nat) => x ++ y) block (ih b)
  unfold row rowRead;rw [r.cuts,walk]

theorem orderInvariant (p : CenterPolicy) : LawOrderInvariant (rowAdapter.{u} p) := by
  intro A B _ _ k xs f past i j
  have rr : row p k (xs.map (Seg.mapEmb f))=row p k xs:=covariant (embedding f) p k xs
  simp [rowAdapter,next,nextOf,rr]

theorem mirrorInvariant (p : CenterPolicy) : LawMirrorInvariant (rowAdapter.{u} p) := by
  intro A _ k xs past i j
  have rr : row p k (xs.map dualSeg)=row p k xs:=covariant (mirror A) p k xs
  simp [rowAdapter,next,nextOf,rr]

theorem allInterface (p : CenterPolicy) : InterfaceLaws (rowAdapter.{u} p) :=
  interfaceLaws_of_clauses (contracts p) (seeded p) (orderInvariant p) (mirrorInvariant p) (stable p)

#print axioms allInterface
end R2.RuleView
