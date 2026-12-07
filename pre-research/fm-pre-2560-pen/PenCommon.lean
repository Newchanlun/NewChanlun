import Chan.Proofs.PenBridge

namespace Fm2560

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

universe u
variable {P : Type u} [LinearOrder P]

/-- 边谓词对应的 `Prop` 关系。 -/
abbrev EdgeRel (edge : LocalFractal P → LocalFractal P → Bool)
    (a b : LocalFractal P) : Prop :=
  edge a b = true

/-- `Option.all` 的命题化等价。 -/
theorem option_all_eq_true_iff {α : Type _} {o : Option α} {p : α → Bool} :
    o.all p = true ↔ ∀ a ∈ o, p a = true := by
  cases o <;> simp

/-- `List.head?` 与链首关系的桥接。 -/
theorem head_rel_of_isChain_cons {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α} (h : (a :: xs).IsChain R) :
    ∀ b ∈ xs.head?, R a b := by
  cases xs with
  | nil => simp
  | cons b bs =>
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (List.isChain_cons_cons.mp h).1

/-- 链去首仍为链。 -/
theorem isChain_tail_of_cons {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α} (h : (a :: xs).IsChain R) :
    xs.IsChain R := by
  cases xs with
  | nil => exact .nil
  | cons b bs => exact (List.isChain_cons_cons.mp h).2

/-- 链加首保持链。 -/
theorem isChain_cons_of_head {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α}
    (hhead : ∀ h ∈ xs.head?, R a h) (hxs : xs.IsChain R) :
    (a :: xs).IsChain R := by
  cases xs with
  | nil => exact List.isChain_singleton a
  | cons b bs => exact List.isChain_cons_cons.mpr ⟨hhead b (by simp), hxs⟩

/-- 链尾加一项保持链。 -/
theorem isChain_append_singleton {α : Type _} {R : α → α → Prop}
    {l : List α} {m x : α}
    (hl : (l ++ [m]).IsChain R) (hmx : R m x) :
    (l ++ [m, x]).IsChain R := by
  induction l with
  | nil =>
    exact List.isChain_cons_cons.mpr ⟨hmx, List.isChain_singleton x⟩
  | cons u us ih =>
    cases us with
    | nil =>
      have hum : R u m := (List.isChain_cons_cons.mp hl).1
      exact List.isChain_cons_cons.mpr ⟨hum, List.isChain_cons_cons.mpr ⟨hmx, List.isChain_singleton x⟩⟩
    | cons v vs =>
      have ⟨huv, htail⟩ := List.isChain_cons_cons.mp hl
      exact List.isChain_cons_cons.mpr ⟨huv, ih htail⟩

/-- `scanFractalsFrom` 产出按 `first` 严格递增、下标不低于起始偏移、且三根对应原列表下标。 -/
theorem scanFractalsFrom_spec (i : Nat) (bs : List (MergedBar P)) :
    (scanFractalsFrom i bs).Pairwise (fun a b => a.first < b.first) ∧
    (∀ f ∈ scanFractalsFrom i bs,
      i ≤ f.first ∧
      bs[f.first - i]? = some f.left ∧
      bs[f.first - i + 1]? = some f.middle ∧
      bs[f.first - i + 2]? = some f.right) := by
  match bs with
  | a :: b :: c :: rest =>
    obtain ⟨hpw, hmem⟩ := scanFractalsFrom_spec (i + 1) (b :: c :: rest)
    have hshift : ∀ f ∈ scanFractalsFrom (i + 1) (b :: c :: rest),
        i ≤ f.first ∧
        (a :: b :: c :: rest)[f.first - i]? = some f.left ∧
        (a :: b :: c :: rest)[f.first - i + 1]? = some f.middle ∧
        (a :: b :: c :: rest)[f.first - i + 2]? = some f.right := by
      intro f hf
      obtain ⟨hle, hl, hm, hr⟩ := hmem f hf
      have hpos : f.first - i = (f.first - (i + 1)) + 1 := by omega
      have hpos1 : f.first - i + 1 = (f.first - (i + 1) + 1) + 1 := by omega
      have hpos2 : f.first - i + 2 = (f.first - (i + 1) + 2) + 1 := by omega
      refine ⟨by omega, ?_, ?_, ?_⟩
      · rw [hpos]; exact hl
      · rw [hpos1]; exact hm
      · rw [hpos2]; exact hr
    simp only [scanFractalsFrom]
    split
    · refine ⟨List.pairwise_cons.mpr ⟨fun f hf => by dsimp; have := (hmem f hf).1; omega, hpw⟩, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · simp
      · exact hshift f hf'
    · refine ⟨List.pairwise_cons.mpr ⟨fun f hf => by dsimp; have := (hmem f hf).1; omega, hpw⟩, ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · simp
      · exact hshift f hf'
    · exact ⟨hpw, hshift⟩
  | [] | [_] | [_, _] =>
    simp [scanFractalsFrom]
termination_by bs.length

/-- `scanLocalFractals` 按 `first` 严格递增。 -/
theorem scanLocalFractals_pairwise_first (bs : List (MergedBar P)) :
    (scanLocalFractals bs).Pairwise (fun a b => a.first < b.first) :=
  (scanFractalsFrom_spec 0 bs).1

/-- `scanLocalFractals` 中每个局部分型的三根与 `bars` 下标对应。 -/
theorem scanLocalFractals_bars_getElem? (bs : List (MergedBar P)) {f : LocalFractal P}
    (hf : f ∈ scanLocalFractals bs) :
    bs[f.first]? = some f.left ∧
    bs[f.center]? = some f.middle ∧
    bs[f.first + 2]? = some f.right := by
  have h := (scanFractalsFrom_spec 0 bs).2 f hf
  simpa [LocalFractal.center] using h.2

/-- 两个按 `f` 严格递增的列表若满足子集关系，则为保序子列。 -/
theorem sublist_of_pairwise_lt_subset {α : Type _} (f : α → Nat) (xs ys : List α)
    (hx : xs.Pairwise (fun a b => f a < f b)) (hy : ys.Pairwise (fun a b => f a < f b))
    (hs : xs ⊆ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs <;> simp_all
  | cons y ys ih =>
    obtain ⟨hy1, hy2⟩ := List.pairwise_cons.mp hy
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨hx1, hx2⟩ := List.pairwise_cons.mp hx
      obtain ⟨hmem, ht⟩ := List.cons_subset.mp hs
      rcases List.mem_cons.mp hmem with rfl | hm
      · apply List.Sublist.cons_cons _ (ih xs hx2 hy2 ?_)
        intro z hz
        rcases List.mem_cons.mp (ht hz) with rfl | h
        · exact False.elim (Nat.lt_irrefl _ (hx1 _ hz))
        · exact h
      · apply List.Sublist.cons _ (ih _ (List.pairwise_cons.mpr ⟨hx1, hx2⟩) hy2 ?_)
        refine List.cons_subset.mpr ⟨hm, ?_⟩
        intro z hz
        rcases List.mem_cons.mp (ht hz) with rfl | h
        · have := hx1 _ hz
          have := hy1 _ hm
          omega
        · exact h

/-- 栈成员成员关系与链不变式。 -/
abbrev MemberInv (S : List (LocalFractal P))
    (edge : LocalFractal P → LocalFractal P → Bool)
    (m : LocalFractal P × List (LocalFractal P)) : Prop :=
  m.1 ∈ S ∧ m.2 ⊆ S ∧ (m.1 :: m.2).reverse.IsChain (EdgeRel edge)

abbrev ClusterInv (S : List (LocalFractal P))
    (edge : LocalFractal P → LocalFractal P → Bool)
    (c : PenPivotCluster P) : Prop :=
  ∀ m ∈ c.first :: c.laterRev, MemberInv S edge m

abbrev StackInv (S : List (LocalFractal P))
    (edge : LocalFractal P → LocalFractal P → Bool)
    (st : List (PenPivotCluster P)) : Prop :=
  ∀ c ∈ st, ClusterInv S edge c

theorem linkPivot_preserves_inv {S : List (LocalFractal P)}
    (edge : LocalFractal P → LocalFractal P → Bool)
    (pr : Option (PenPivotCluster P)) (x : LocalFractal P)
    (hx : x ∈ S) (hpr : ∀ c ∈ pr, ClusterInv S edge c)
    {m : LocalFractal P × List (LocalFractal P)}
    (hm : penPivots.linkPivot edge pr x = some m) :
    MemberInv S edge m := by
  cases pr with
  | none =>
    simp only [penPivots.linkPivot, Option.some.injEq] at hm
    subst hm
    exact ⟨hx, by simp, by simp⟩
  | some c =>
    simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hm
    obtain ⟨⟨u, pref⟩, hhead, rfl⟩ := hm
    have hfilt := List.mem_filter.mp (List.mem_of_head? hhead)
    obtain ⟨huS, hprefS, hchain⟩ := hpr c (by simp) (u, pref) hfilt.1
    refine ⟨hx, List.cons_subset.mpr ⟨huS, hprefS⟩, ?_⟩
    have hch' : (pref.reverse ++ [u]).IsChain (EdgeRel edge) := by simpa using hchain
    have hres := isChain_append_singleton hch' hfilt.2
    simpa [List.reverse_cons, List.append_assoc] using hres

theorem rewindPivots_preserves_inv {S : List (LocalFractal P)}
    (edge : LocalFractal P → LocalFractal P → Bool) (x : LocalFractal P) (hx : x ∈ S)
    (st ys : List (PenPivotCluster P)) (hst : StackInv S edge st)
    (hrew : penPivots.rewindPivots edge x st = some ys) :
    StackInv S edge ys ∧ ys ≠ [] := by
  match st with
  | [] =>
    rw [penPivots.rewindPivots.eq_def] at hrew
    simp at hrew
  | p :: rest =>
    rw [penPivots.rewindPivots.eq_def] at hrew
    by_cases hbet : penPivots.betterExtreme x p.first.1 = true
    · simp only [hbet, ↓reduceIte] at hrew
      cases hlink : penPivots.linkPivot edge rest.head? x with
      | some m =>
        simp only [hlink, Option.some.injEq] at hrew
        subst ys
        have hrest : StackInv S edge rest := fun c hc => hst c (List.mem_cons_of_mem _ hc)
        have hm := linkPivot_preserves_inv edge rest.head? x hx
          (fun c hc => hrest c (List.mem_of_head? hc)) hlink
        refine ⟨?_, by simp⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          subst hu
          exact hm
        · exact hrest c hc'
      | none =>
        simp only [hlink] at hrew
        cases rest with
        | nil => contradiction
        | cons _ earlier =>
          exact rewindPivots_preserves_inv edge x hx earlier ys
            (fun c hc => hst c (by simp [hc])) hrew
    · simp [hbet] at hrew
termination_by st.length

theorem stepPivots_preserves_inv {S : List (LocalFractal P)}
    (edge : LocalFractal P → LocalFractal P → Bool)
    (st : List (PenPivotCluster P)) (x : LocalFractal P)
    (hst : StackInv S edge st) (hx : x ∈ S) :
    StackInv S edge (penPivots.stepPivots edge st x) ∧
    penPivots.stepPivots edge st x ≠ [] := by
  cases st with
  | nil =>
    simp only [penPivots.stepPivots]
    refine ⟨?_, by simp⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst hm
    exact ⟨hx, by simp, by simp⟩
  | cons a rest =>
    simp only [penPivots.stepPivots]
    split
    · cases hlink : penPivots.linkPivot edge rest.head? x with
      | none => exact ⟨hst, by simp⟩
      | some m =>
        have hrest : StackInv S edge rest := fun c hc => hst c (List.mem_cons_of_mem _ hc)
        have hm := linkPivot_preserves_inv edge rest.head? x hx
          (fun c hc => hrest c (List.mem_of_head? hc)) hlink
        refine ⟨?_, by simp⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · intro u hu
          simp only [List.mem_cons] at hu
          rcases hu with rfl | rfl | hu'
          · exact hst a (by simp) a.first (by simp)
          · exact hm
          · exact hst a (by simp) u (by simp [hu'])
        · exact hrest c hc'
    · split
      · cases hrew : penPivots.rewindPivots edge x (a :: rest) with
        | none => exact ⟨hst, by simp⟩
        | some ys => exact rewindPivots_preserves_inv edge x hx (a :: rest) ys hst hrew
      · cases hlink : penPivots.linkPivot edge (some a) x with
        | some m =>
          have hm := linkPivot_preserves_inv edge (some a) x hx
            (by simpa using hst a (by simp)) hlink
          refine ⟨?_, by simp⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu
            exact hm
          · exact hst c hc'
        | none =>
          cases hrew : penPivots.rewindPivots edge x rest with
          | none => exact ⟨hst, by simp⟩
          | some ys =>
            exact rewindPivots_preserves_inv edge x hx rest ys
              (fun c hc => hst c (List.mem_cons_of_mem _ hc)) hrew

theorem foldl_stepPivots_inv {S : List (LocalFractal P)}
    (edge : LocalFractal P → LocalFractal P → Bool)
    (xs : List (LocalFractal P)) (hxs : xs ⊆ S)
    (st : List (PenPivotCluster P)) (hst : StackInv S edge st) :
    StackInv S edge (xs.foldl (penPivots.stepPivots edge) st) ∧
    (st ≠ [] ∨ xs ≠ [] → xs.foldl (penPivots.stepPivots edge) st ≠ []) := by
  induction xs generalizing st with
  | nil =>
    exact ⟨hst, fun h => h.elim id (fun hne => absurd rfl hne)⟩
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.cons_subset.mp hxs
    obtain ⟨hst', hne'⟩ := stepPivots_preserves_inv edge st a hst ha
    obtain ⟨hfin, hfin_ne⟩ := ih has (penPivots.stepPivots edge st a) hst'
    exact ⟨hfin, fun _ => hfin_ne (Or.inl hne')⟩

/-- 单步 `penRepair` 保持：成员属于 `allPivots`、合法边链、与前驱衔接、以及非空性。 -/
theorem penRepair_preserves_all (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P))
      (ys : List (LocalFractal P)),
      xs ⊆ allPivots →
      xs.IsChain (EdgeRel edge) →
      (∀ p ∈ prior, ∀ h ∈ xs.head?, EdgeRel edge p h) →
      penPivots.penRepair tie edge allPivots prior xs = some ys →
      ys ⊆ allPivots ∧
      ys.IsChain (EdgeRel edge) ∧
      (∀ p ∈ prior, ∀ h ∈ ys.head?, EdgeRel edge p h) ∧
      ys ≠ [] := by
  intro xs
  induction xs with
  | nil =>
    intro prior ys _ _ _ hrep
    simp [penPivots.penRepair] at hrep
  | cons a rest ih =>
    intro prior ys hxs hchain hprior hrep
    obtain ⟨ha_mem, hrest_mem⟩ := List.cons_subset.mp hxs
    have hrest_chain : rest.IsChain (EdgeRel edge) := isChain_tail_of_cons hchain
    have ha_next : ∀ b ∈ rest.head?, EdgeRel edge a b := head_rel_of_isChain_cons hchain
    have hprior_a : ∀ p ∈ prior, EdgeRel edge p a := fun p hp => hprior p hp a (by simp)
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
      rw [hprior_none] at hprep ⊢
      simp only [Option.isNone_none, ↓reduceIte] at hprep
      obtain ⟨z, hzmem, hz⟩ := List.exists_of_findSome?_eq_some hprep
      by_cases hcond : (penPivots.equalExtreme z a && rest.head?.all (edge z ·)) = true
      · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
        obtain ⟨u, hfind, hpair⟩ := hz
        cases hpair
        have hux : EdgeRel edge x y := by simpa [EdgeRel] using List.find?_some hfind
        have hu_mem : x ∈ allPivots := List.mem_of_find?_eq_some hfind
        have hz_mem : y ∈ allPivots :=
          (List.cons_subset.mpr ⟨ha_mem, fun _ h => h⟩ : a :: allPivots ⊆ allPivots) hzmem
        have hz_next : ∀ b ∈ rest.head?, EdgeRel edge y b :=
          option_all_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).2
        refine ⟨List.cons_subset.mpr ⟨hu_mem, List.cons_subset.mpr ⟨hz_mem, hrest_mem⟩⟩,
          List.isChain_cons_cons.mpr ⟨hux, isChain_cons_of_head hz_next hrest_chain⟩,
          by simp, by simp⟩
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
            have hzv : EdgeRel edge x y := List.find?_some hfind
            have hv_mem : y ∈ allPivots := List.mem_of_find?_eq_some hfind
            have hz_mem : x ∈ allPivots :=
              (List.cons_subset.mpr ⟨ha_mem, fun _ h => h⟩ : a :: allPivots ⊆ allPivots) hzmem
            have hprior_z : ∀ p ∈ prior, EdgeRel edge p x :=
              option_all_eq_true_iff.mp (Bool.and_eq_true _ _ |>.mp hcond).2
            refine ⟨List.cons_subset.mpr ⟨hz_mem, List.cons_subset.mpr ⟨hv_mem, by simp⟩⟩,
              List.isChain_cons_cons.mpr ⟨hzv, List.isChain_singleton y⟩,
              ?_, by simp⟩
            intro p hp h hh
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
            subst hh
            exact hprior_z p hp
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
          have hx_mem : x ∈ allPivots := List.mem_of_find?_eq_some hfind
          have hx_cond := List.find?_some hfind
          simp only [Bool.and_eq_true] at hx_cond
          have hprior_x : ∀ p ∈ prior, EdgeRel edge p x := option_all_eq_true_iff.mp hx_cond.1.2
          have hx_next : ∀ b ∈ rest.head?, EdgeRel edge x b := option_all_eq_true_iff.mp hx_cond.2
          refine ⟨List.cons_subset.mpr ⟨hx_mem, hrest_mem⟩,
            isChain_cons_of_head hx_next hrest_chain, ?_, by simp⟩
          intro p hp h hh
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
          subst hh
          exact hprior_x p hp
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
            | nil => simp at hins
            | cons b bs =>
              simp only [List.head?_cons, Option.bind_some] at hins
              obtain ⟨u, hum, hu⟩ := List.exists_of_findSome?_eq_some hins
              by_cases hau : edge a u = true
              · simp only [hau, ↓reduceIte, Option.map_eq_some_iff] at hu
                obtain ⟨v, hfind_v, hpair⟩ := hu
                cases hpair
                have huv_vb := List.find?_some hfind_v
                simp only [Bool.and_eq_true] at huv_vb
                have hu_mem : x ∈ allPivots := (List.mem_filter.mp hum).1
                have hv_mem : y ∈ allPivots := (List.mem_filter.mp (List.mem_of_find?_eq_some hfind_v)).1
                refine ⟨List.cons_subset.mpr ⟨ha_mem,
                    List.cons_subset.mpr ⟨hu_mem, List.cons_subset.mpr ⟨hv_mem, hrest_mem⟩⟩⟩,
                  List.isChain_cons_cons.mpr ⟨hau,
                    List.isChain_cons_cons.mpr ⟨huv_vb.1,
                      List.isChain_cons_cons.mpr ⟨huv_vb.2, hrest_chain⟩⟩⟩,
                  ?_, by simp⟩
                intro p hp h hh
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
                subst hh
                exact hprior_a p hp
              · simp [hau] at hu
          | none =>
            simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨rest', hrec, hys⟩ := hrep
            subst hys
            have hprior_some : ∀ p ∈ some a, ∀ h ∈ rest.head?, EdgeRel edge p h := by
              intro p hp h hh
              simp only [Option.mem_def, Option.some.injEq] at hp
              subst hp
              exact ha_next h hh
            obtain ⟨hmem', hch', ha_rest', _⟩ := ih (some a) rest' hrest_mem hrest_chain hprior_some hrec
            have ha_head' : ∀ h ∈ rest'.head?, EdgeRel edge a h := fun h hh => ha_rest' a (by simp) h hh
            refine ⟨List.cons_subset.mpr ⟨ha_mem, hmem'⟩,
              isChain_cons_of_head ha_head' hch', ?_, by simp⟩
            intro p hp h hh
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
            subst hh
            exact hprior_a p hp

/-- `saturatePivots` 保持成员关系、合法边链与非空性。 -/
theorem saturatePivots_preserves_all (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) :
    ∀ (fuel : Nat) (xs : List (LocalFractal P)),
      xs ⊆ allPivots →
      xs.IsChain (EdgeRel edge) →
      let out := penPivots.saturatePivots tie edge allPivots fuel xs
      out ⊆ allPivots ∧ out.IsChain (EdgeRel edge) ∧ (xs ≠ [] → out ≠ []) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hsub hch
    exact ⟨hsub, hch, id⟩
  | succ f ih =>
    intro xs hsub hch
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie edge allPivots none xs with
    | none => exact ⟨hsub, hch, id⟩
    | some ys =>
      obtain ⟨hsub', hch', _, hne'⟩ := penRepair_preserves_all tie edge allPivots xs none ys hsub hch (by simp) hrep
      obtain ⟨hsub'', hch'', hne''⟩ := ih ys hsub' hch'
      exact ⟨hsub'', hch'', fun _ => hne'' hne'⟩

/-- `penPivots` 的输出是 `scanLocalFractals` 的保序子列。 -/
theorem penPivots_sublist (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).Sublist (scanLocalFractals bars) := by
  let S := scanLocalFractals bars
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  let st := S.foldl (penPivots.stepPivots edge) []
  have hst : StackInv S edge st := (foldl_stepPivots_inv edge S (fun _ h => h) [] (by simp [StackInv])).1
  have hinit_sub : ((st.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []) ⊆ S := by
    cases h : st with
    | nil => simp
    | cons c cs =>
      have hm := hst c (by simp [h]) c.first (by simp)
      intro z hz
      simp only [List.head?_cons, Option.map_some, Option.getD_some, List.mem_reverse, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hm.1
      · exact hm.2.1 hz'
  have hinit_ch : ((st.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []).IsChain (EdgeRel edge) := by
    cases h : st with
    | nil => simp
    | cons c cs =>
      have hm := hst c (by simp [h]) c.first (by simp)
      simpa using hm.2.2
  have hsub : penPivots r bars tie ⊆ S :=
    (saturatePivots_preserves_all tie edge S (2 * S.length ^ 2 + 1) _ hinit_sub hinit_ch).1
  have hch : (penPivots r bars tie).IsChain (fun a b => a.first < b.first) :=
    (Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bars tie).imp (fun {_ _} h => by have := h.2.1; omega)
  exact sublist_of_pairwise_lt_subset LocalFractal.first _ _ hch.pairwise (scanLocalFractals_pairwise_first bars) hsub

end Fm2560
