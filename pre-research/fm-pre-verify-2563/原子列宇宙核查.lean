import Chan.Proofs.PenBridge
open Chan.Defs.Base
namespace AuditSublist
variable {P : Type _} [LinearOrder P]
private abbrev F (P : Type _) [LinearOrder P] := LocalFractal P
private abbrev E (P : Type _) [LinearOrder P] := F P → F P → Bool
private abbrev M (P : Type _) [LinearOrder P] := F P × List (F P)
private abbrev mOK (S : List (F P)) (m : M P) := m.1 ∈ S ∧ m.2 ⊆ S
private abbrev cOK (S : List (F P)) (c : PenPivotCluster P) := ∀ m ∈ c.first :: c.laterRev, mOK S m
private abbrev sOK (S : List (F P)) (ss : List (PenPivotCluster P)) := ∀ c ∈ ss, cOK S c
private theorem link {S : List (F P)} (e : E P) (pr : Option (PenPivotCluster P)) (x : F P)
    (hx : x ∈ S) (hp : ∀ c ∈ pr, cOK S c) (m : M P) (hm : penPivots.linkPivot e pr x = some m) : mOK S m := by
  cases pr with
  | none => simp [penPivots.linkPivot] at hm; subst m; exact ⟨hx,by simp⟩
  | some c =>
    simp only [penPivots.linkPivot,Option.map_eq_some_iff] at hm
    obtain ⟨⟨v,vs⟩,hh,rfl⟩ := hm
    have hv := hp c (by simp) (v,vs) (List.mem_filter.mp (List.mem_of_head? hh)).1
    exact ⟨hx,List.cons_subset.mpr hv⟩
private theorem rew {S : List (F P)} (e : E P) (x : F P) (hx : x ∈ S)
    (ss ys : List (PenPivotCluster P)) (hs : sOK S ss)
    (h : penPivots.rewindPivots e x ss = some ys) : sOK S ys := by
  induction ss using penPivots.rewindPivots.induct e x generalizing ys <;>
    rw [penPivots.rewindPivots.eq_def] at h <;> simp_all only [↓reduceIte]
  all_goals try contradiction
  case case2 p rest _ m hl =>
    simp_all only [Option.some.injEq]
    subst ys
    have hm := link e rest.head? x hx (fun c hc => hs c (List.mem_cons_of_mem _ (List.mem_of_head? hc))) m hl
    simpa [sOK,cOK] using And.intro hm (show sOK S rest from fun c hc => hs c (by simp [hc]))
  case case3 =>
    rename_i ih
    exact ih ys (fun c hc => hs c (by simp [hc])) rfl
private theorem step {S : List (F P)} (e : E P) (ss : List (PenPivotCluster P)) (x : F P)
    (hs : sOK S ss) (hx : x ∈ S) : sOK S (penPivots.stepPivots e ss x) := by
  cases ss with
  | nil => simp [penPivots.stepPivots,sOK,cOK,mOK,hx]
  | cons c cs =>
    simp only [penPivots.stepPivots]
    split <;> split <;> (try split)
    all_goals try assumption
    · rename_i m hm
      have hc := hs c (by simp)
      have h := link e cs.head? x hx (fun z hz => hs z (List.mem_cons_of_mem _ (List.mem_of_head? hz))) m hm
      simp_all [sOK,cOK]
      grind
    · cases h : penPivots.rewindPivots e x (c :: cs) with
      | none => exact hs
      | some ys => exact rew e x hx _ _ hs h
    · rename_i m hm
      have h := link e (some c) x hx (by simpa using hs c (by simp)) m hm
      simpa [sOK,cOK] using And.intro h hs
    · cases h : penPivots.rewindPivots e x cs with
      | none => exact hs
      | some ys => exact rew e x hx _ _ (fun z hz => hs z (by simp [hz])) h

private theorem folded {S : List (F P)} (e : E P) (xs : List (F P)) (h : xs ⊆ S)
    (ss : List (PenPivotCluster P)) (hs : sOK S ss) : sOK S (xs.foldl (penPivots.stepPivots e) ss) := by
  induction xs generalizing ss with
  | nil => exact hs
  | cons a as ih => exact ih (List.cons_subset.mp h).2 _ (step e _ a hs ((List.cons_subset.mp h).1))

private theorem repair (tie : PenTiePolicy) (edge : E P) (allPivots : List (F P))
    (xs : List (F P)) (prior : Option (F P)) (ys : List (F P))
    (hxs : xs ⊆ allPivots) (hrep : penPivots.penRepair tie edge allPivots prior xs = some ys) : ys ⊆ allPivots := by
  induction xs generalizing prior ys with
  | nil => simp [penPivots.penRepair] at hrep
  | cons a rest ih =>
    obtain ⟨ha,hrest⟩ := List.cons_subset.mp hxs
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    generalize hprep :
      (if prior.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && rest.head?.all (edge x ·) then
            (allPivots.find? (edge · x)).map (·, x)
          else none)
      else none) = prepend at hrep
    generalize happ :
      (if rest.head?.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && prior.all (edge · x) then
            (allPivots.find? (edge x ·)).map (x, ·)
          else none)
      else none) = append at hrep
    cases prepend with
    | some xy =>
      rcases xy with ⟨x, y⟩
      simp only [Option.some.injEq] at hrep
      subst hrep
      have hprior_none : prior = none := by
        cases prior with
        | none => rfl
        | some _ => simp at hprep
      rw [hprior_none] at hprep
      simp only [Option.isNone_none, ↓reduceIte] at hprep
      obtain ⟨z, hzmem, hz⟩ := List.exists_of_findSome?_eq_some hprep
      by_cases hcond : (penPivots.equalExtreme z a && rest.head?.all (edge z ·)) = true
      · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
        obtain ⟨u, hfind, hpair⟩ := hz
        cases hpair
        exact List.cons_subset.mpr ⟨List.mem_of_find?_eq_some hfind,
          List.cons_subset.mpr ⟨(List.cons_subset.mpr ⟨ha, fun _ h => h⟩ : a :: allPivots ⊆ allPivots) hzmem,hrest⟩⟩
      · simp [hcond] at hz
    | none =>
      cases append with
      | some xy =>
        rcases xy with ⟨x, y⟩
        simp only [Option.some.injEq] at hrep
        subst hrep
        by_cases hnext_none : rest.head?.isNone = true
        · simp only [hnext_none, ↓reduceIte] at happ
          obtain ⟨z, hzmem, hz⟩ := List.exists_of_findSome?_eq_some happ
          by_cases hcond : (penPivots.equalExtreme z a && prior.all (edge · z)) = true
          · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
            obtain ⟨v, hfind, hpair⟩ := hz
            cases hpair
            exact List.cons_subset.mpr ⟨(List.cons_subset.mpr ⟨ha, fun _ h => h⟩ : a :: allPivots ⊆ allPivots) hzmem, by simpa using List.mem_of_find?_eq_some hfind⟩
          · simp [hcond] at hz
        · simp [hnext_none] at happ
      | none =>
        dsimp only at hrep
        cases hfind : allPivots.find? (fun x =>
            penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·)) with
        | some x =>
          rw [hfind] at hrep
          simp only [Option.some.injEq] at hrep
          subst hrep
          exact List.cons_subset.mpr ⟨List.mem_of_find?_eq_some hfind,hrest⟩
        | none =>
          rw [hfind] at hrep
          dsimp only at hrep
          generalize hins :
            (rest.head?.bind fun b =>
              let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
              interior.findSome? fun x =>
                if edge a x then (interior.find? (fun y => edge x y && edge y b)).map (x, ·)
                else none) = insertions at hrep
          cases insertions with
          | some xy =>
            rcases xy with ⟨x, y⟩
            simp only [Option.some.injEq] at hrep
            subst hrep
            cases rest with
            | nil =>
              simp at hins
            | cons b bs =>
              simp only [List.head?_cons, Option.bind_some] at hins
              obtain ⟨u, hum, hu⟩ := List.exists_of_findSome?_eq_some hins
              by_cases hau : edge a u = true
              · simp only [hau, ↓reduceIte, Option.map_eq_some_iff] at hu
                obtain ⟨v, hfind_v, hpair⟩ := hu
                cases hpair
                exact List.cons_subset.mpr ⟨ha,List.cons_subset.mpr ⟨(List.mem_filter.mp hum).1,
                   List.cons_subset.mpr ⟨(List.mem_filter.mp (List.mem_of_find?_eq_some hfind_v)).1,hrest⟩⟩⟩
              · simp [hau] at hu
          | none =>
            simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨rest', hrec, hys⟩ := hrep
            subst hys
            exact List.cons_subset.mpr ⟨ha,ih _ _ hrest hrec⟩

private theorem saturated (tie : PenTiePolicy) (e : E P) (S : List (F P)) (n : Nat)
    (xs : List (F P)) (hx : xs ⊆ S) : penPivots.saturatePivots tie e S n xs ⊆ S := by
  induction n generalizing xs with
  | zero => exact hx
  | succ n ih =>
    simp only [penPivots.saturatePivots]
    cases h : penPivots.penRepair tie e S none xs with
    | none => exact hx
    | some ys => exact ih ys (repair _ _ _ _ _ _ hx h)

theorem members (r : PenRule) (bs : List (MergedBar P)) (tie : PenTiePolicy) :
    penPivots r bs tie ⊆ scanLocalFractals bs := by
  let S := scanLocalFractals bs
  let e : E P := fun a b => decide (ValidPenPair r bs a b)
  let st := S.foldl (penPivots.stepPivots e) []
  have hs : sOK S st := folded e S (by rfl) [] (by simp [sOK])
  apply saturated
  change ((st.head?.map _).getD []) ⊆ S
  cases h : st with
  | nil => simp
  | cons c cs =>
    have hm := hs c (by simp [h]) c.first (by simp)

    intro z hz
    simp at hz
    rcases hz with hz | rfl
    · exact hm.2 hz
    · exact hm.1

private theorem scanOrder (i : Nat) (bs : List (MergedBar P)) :
    (scanFractalsFrom i bs).Pairwise (fun a b => a.first < b.first) ∧
    ∀ f ∈ scanFractalsFrom i bs, i ≤ f.first := by
  match bs with
  | a :: b :: c :: rest =>
    obtain ⟨ht,hm⟩ := scanOrder (i+1) (b :: c :: rest)
    simp only [scanFractalsFrom]
    split <;> simp_all only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, Nat.le_refl, true_and]
    all_goals grind
  | [] | [_] | [_,_] => simp [scanFractalsFrom]
termination_by bs.length

private theorem orderedSub {α : Type _} (f : α → Nat) (xs ys : List α)
    (hx : xs.Pairwise (fun a b => f a < f b)) (hy : ys.Pairwise (fun a b => f a < f b))
    (hs : xs ⊆ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs <;> simp_all
  | cons y ys ih =>
    obtain ⟨hy1,hy2⟩ := List.pairwise_cons.mp hy
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨hx1,hx2⟩ := List.pairwise_cons.mp hx
      obtain ⟨hmem,ht⟩ := List.cons_subset.mp hs
      rcases List.mem_cons.mp hmem with rfl | hm
      · apply List.Sublist.cons_cons _ (ih xs hx2 hy2 ?_)
        intro z hz
        rcases List.mem_cons.mp (ht hz) with rfl | h
        · exact False.elim (Nat.lt_irrefl _ (hx1 _ hz))
        · exact h
      · apply List.Sublist.cons _ (ih _ (List.pairwise_cons.mpr ⟨hx1,hx2⟩) hy2 ?_)
        refine List.cons_subset.mpr ⟨hm,?_⟩
        intro z hz
        rcases List.mem_cons.mp (ht hz) with rfl | h
        · have := hx1 _ hz
          have := hy1 _ hm
          omega
        · exact h

theorem penPivots_sublist (r : PenRule) (bs : List (MergedBar P)) (tie : PenTiePolicy) :
    (penPivots r bs tie).Sublist (scanLocalFractals bs) := by
  have ch := Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bs tie
  have hh : (penPivots r bs tie).IsChain (fun a b => a.first < b.first) :=
    ch.imp (fun {_ _} h => by have := h.2.1; omega)
  exact orderedSub LocalFractal.first _ _ (hh.pairwise) (scanOrder 0 bs).1 (members r bs tie)
#print axioms penPivots_sublist
end AuditSublist
set_option pp.universes true in
#check @AuditSublist.members
set_option pp.universes true in
#check @AuditSublist.penPivots_sublist
