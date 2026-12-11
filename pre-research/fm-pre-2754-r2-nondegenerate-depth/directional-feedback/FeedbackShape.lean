import FeedbackCore
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional
namespace R2.Feedback
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}

theorem ends_agree (p : CenterPolicy) (xs : List (Seg P)) (a : Nat) (cs : List Nat) {fs : List (Finished xs)}
    (e : readCertified p xs a cs = some fs) :
    ends (readPairs p xs a cs) = fs.map Finished.stop := by
  induction cs generalizing a fs with
  | nil => simp [readCertified] at e;subst fs;rfl
  | cons j js ih =>
    cases eq : readBlock p xs a j with
    | none => simp [readCertified,eq] at e
    | some q =>
      cases er : readCertified p xs j js with
      | none => simp [readCertified,eq,er] at e
      | some rest =>
        simp [readCertified,eq,er] at e;subst fs
        have h := ih j er
        change _ = (_ ++ rest).map Finished.stop
        simp [readPairs,ends,mark,eq,List.map_map,Function.comp_def,view,extendBook] at h ⊢
        exact h

private theorem tileShape {a b : Nat} {fs : List (Finished xs)} (ha : a≤xs.length)
    (t : Tiled a b fs) :
    (a :: fs.map Finished.stop).IsChain (· < ·) ∧
    (∀ i ∈ a :: fs.map Finished.stop, i ≤ xs.length) ∧
    (fs.map Finished.stop).getLastD a=b := by
  induction fs generalizing a with
  | nil => exact ⟨.singleton a,by simpa using ha,t⟩
  | cons f fs ih =>
    obtain ⟨fa,_,cv⟩ := t
    obtain ⟨ch,bd,tail⟩ := ih f.bounded.2 cv
    exact ⟨.cons_cons (fa ▸ f.bounded.1) ch,by simpa using And.intro ha bd,
       by simpa only [List.map_cons,List.getLastD_cons] using tail⟩

theorem shape (p : CenterPolicy) (k : Nat) (s : Stage P) :
    (0 :: localEnds p k s).IsChain (· < ·) ∧
    (∀ i ∈ 0 :: localEnds p k s, i≤s.items.length) ∧
    (localEnds p k s).getLastD 0 =
      (confirmedRow (carryNineRule CarryNineParams.default) k s.items).getLastD 0 := by
  obtain ⟨fs,go,cv⟩ := confirmedTiling p s.items k
  have e := ends_agree p s.items _ _ go
  change (0 :: ends _).IsChain _ ∧ (∀ i ∈ 0 :: ends _, _) ∧ (ends _).getLastD 0 = _
  unfold rowRead;rw [e];exact tileShape (Nat.zero_le _) cv

theorem local_mono (p : CenterPolicy) (k : Nat) {s t : Stage P} (pre : s.items <+: t.items) :
    localEnds p k s <+: localEnds p k t := by
  obtain ⟨tail,e⟩ := stableRow p pre k
  change ends _ <+: ends _
  rw [←e];exact ⟨ends tail,List.flatMap_append.symm⟩

#print axioms shape
#print axioms local_mono
end R2.Feedback
