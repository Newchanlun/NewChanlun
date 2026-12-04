import ChanExplore.RawMain

namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

private abbrev Edge (P : Type _) [LinearOrder P] := LocalFractal P → LocalFractal P → Bool

private abbrev Chain (edge : Edge P) := List.IsChain (fun a b => edge a b = true)

-- 栈帧的每个候选都携带独立的逆序合法前缀；不要求它与物理栈尾相同。
private def prefixOK (edge : Edge P) (m : LocalFractal P × List (LocalFractal P)) : Prop :=
  (m.1 :: m.2).IsChain (fun a b => edge b a = true)

private def clusterOK (edge : Edge P) (c : PenPivotCluster P) : Prop :=
  ∀ m ∈ c.first :: c.laterRev, prefixOK edge m

private def stackOK (edge : Edge P) (stack : List (PenPivotCluster P)) : Prop :=
  ∀ c ∈ stack, clusterOK edge c

private theorem head_mem_of_some {α : Type _} {xs : List α} {x : α}
    (h : xs.head? = some x) : x ∈ xs := by
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp h
  exact List.mem_cons_self

private theorem stack_head_ok {edge : Edge P} {stack : List (PenPivotCluster P)}
    (h : stackOK edge stack) :
    ∀ c, stack.head? = some c → clusterOK edge c :=
  fun c hc => h c (head_mem_of_some hc)

private theorem stack_cons_ok {edge : Edge P} {m : LocalFractal P × List (LocalFractal P)}
    {stack : List (PenPivotCluster P)} (hm : prefixOK edge m) (hs : stackOK edge stack) :
    stackOK edge (⟨m, []⟩ :: stack) := by
  simpa [stackOK, clusterOK] using And.intro hm hs

private theorem linkPivot_ok (edge : Edge P) (prior : Option (PenPivotCluster P))
    (x : LocalFractal P) (hp : ∀ c, prior = some c → clusterOK edge c)
    {m : LocalFractal P × List (LocalFractal P)}
    (h : penPivots.linkPivot edge prior x = some m) : prefixOK edge m := by
  cases prior with
  | none =>
    simp [penPivots.linkPivot] at h
    subst m
    exact List.isChain_singleton _
  | some c =>
    simp only [penPivots.linkPivot, Option.map_eq_some_iff] at h
    obtain ⟨⟨y, pre⟩, hy, rfl⟩ := h
    obtain ⟨hyc, he⟩ := List.mem_filter.mp (head_mem_of_some hy)
    exact List.isChain_cons_cons.mpr ⟨he, hp c rfl _ hyc⟩

private theorem rewindPivots_ok (edge : Edge P) (x : LocalFractal P)
    (stack : List (PenPivotCluster P)) (hs : stackOK edge stack)
    {res : List (PenPivotCluster P)} (h : penPivots.rewindPivots edge x stack = some res) :
    stackOK edge res := by
  induction stack using penPivots.rewindPivots.induct edge x with
  | case1 => simp [penPivots.rewindPivots] at h
  | case2 p rest hb m hm =>
    unfold penPivots.rewindPivots at h
    rw [ite_eq_left hb, hm] at h
    cases h
    have hr : stackOK edge rest := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    exact stack_cons_ok (linkPivot_ok edge _ x (stack_head_ok hr) hm) hr
  | case3 p hb head earlier hn ih =>
    unfold penPivots.rewindPivots at h
    rw [ite_eq_left hb, hn] at h
    exact ih (fun c hc => hs c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))) h
  | case4 p hb hn =>
    unfold penPivots.rewindPivots at h
    rw [ite_eq_left hb, hn] at h
    contradiction
  | case5 p rest hb =>
    unfold penPivots.rewindPivots at h
    rw [ite_eq_right hb] at h
    contradiction

private theorem getD_ok {α : Type _} {ok : α → Prop} (o : Option α) (fallback : α)
    (hf : ok fallback) (ho : ∀ x, o = some x → ok x) : ok (o.getD fallback) := by
  cases o with
  | none => exact hf
  | some x => exact ho x rfl

private theorem stepPivots_ok (edge : Edge P) (stack : List (PenPivotCluster P))
    (x : LocalFractal P) (hs : stackOK edge stack) :
    stackOK edge (penPivots.stepPivots edge stack x) := by
  cases stack with
  | nil => exact stack_cons_ok (List.isChain_singleton x) (by simp [stackOK])
  | cons a rest =>
    have ha : clusterOK edge a := hs a (by simp)
    have hr : stackOK edge rest := fun c hc => hs c (List.mem_cons_of_mem _ hc)
    rw [penPivots.stepPivots]
    split
    · split
      · exact hs
      · rename_i m hm
        have hv := linkPivot_ok edge _ x (stack_head_ok hr) hm
        have hc : clusterOK edge { a with laterRev := m :: a.laterRev } := by
          intro y hy
          rcases List.mem_cons.mp hy with hy | hy
          · exact ha y (List.mem_cons.mpr (Or.inl hy))
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact hv
            · exact ha y (List.mem_cons_of_mem _ hy)
        simpa [stackOK, List.forall_mem_cons] using And.intro hc hr
    · split
      · exact getD_ok _ _ hs (fun _ h => rewindPivots_ok edge x _ hs h)
      · split
        · rename_i m hm
          exact stack_cons_ok (linkPivot_ok edge _ x (by simpa using ha) hm) hs
        · exact getD_ok _ _ hs (fun _ h => rewindPivots_ok edge x _ hr h)

private theorem online_chain (edge : Edge P) (candidates : List (LocalFractal P)) :
    Chain edge
      (((candidates.foldl (penPivots.stepPivots edge) []).head?.map
        (fun c => (c.first.1 :: c.first.2).reverse)).getD []) := by
  have hs : stackOK edge (candidates.foldl (penPivots.stepPivots edge) []) :=
    List.foldlRecOn (motive := stackOK edge) candidates _ (by simp [stackOK])
      (fun s h x _ => stepPivots_ok edge s x h)
  generalize candidates.foldl (penPivots.stepPivots edge) [] = stack at hs ⊢
  cases stack with
  | nil => exact List.IsChain.nil
  | cons c cs =>
    exact List.isChain_reverse.mpr (hs c (by simp) c.first (by simp))

-- 修补在给定左邻的作用域内进行；递归右移时把保留端点传作左邻。
private abbrev chainFrom (edge : Edge P) (prior : Option (LocalFractal P))
    (xs : List (LocalFractal P)) : Prop := Chain edge (prior.toList ++ xs)

private theorem chainFrom_cons (edge : Edge P) (prior : Option (LocalFractal P))
    (a : LocalFractal P) (rest : List (LocalFractal P)) :
    chainFrom edge prior (a :: rest) ↔
      prior.all (edge · a) = true ∧ rest.head?.all (edge a) = true ∧ Chain edge rest := by
  cases prior <;> cases rest <;> simp [chainFrom, List.isChain_cons_cons]

private theorem findSomeIf_ok {α β γ : Type _}
    {xs : List α} {ys : List β} {test : α → Bool} {edge : α → β → Bool}
    {emit : α → β → γ} {z : γ}
    (h : xs.findSome? (fun x =>
      if test x then (ys.find? (edge x)).map (emit x) else none) = some z) :
    ∃ x y, test x = true ∧ edge x y = true ∧ emit x y = z := by
  obtain ⟨_, x, _, _, hx, _⟩ := List.findSome?_eq_some_iff.mp h
  split at hx
  · rename_i ht
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨x, y, ht, List.find?_some hy, rfl⟩
  · contradiction

private theorem penRepair_ok (tie : PenTiePolicy) (edge : Edge P)
    (allPivots : List (LocalFractal P)) (prior : Option (LocalFractal P))
    (xs : List (LocalFractal P)) (hc : chainFrom edge prior xs)
    {ys : List (LocalFractal P)} (hr : penPivots.penRepair tie edge allPivots prior xs = some ys) :
    chainFrom edge prior ys := by
  induction xs generalizing prior ys with
  | nil => simp [penPivots.penRepair] at hr
  | cons a rest ih =>
    obtain ⟨hleft, hright, htail⟩ := (chainFrom_cons edge prior a rest).mp hc
    rw [penPivots.penRepair] at hr
    split at hr
    · rename_i x y hp
      cases hr
      split at hp
      · rename_i hn
        have hnone := Option.isNone_iff_eq_none.mp hn
        obtain ⟨b, c, ht, he, hz⟩ := findSomeIf_ok hp
        cases hz
        rw [hnone]
        exact List.isChain_cons_cons.mpr ⟨he,
          (chainFrom_cons edge none y rest).mpr ⟨rfl, (Bool.and_eq_true_iff.mp ht).2, htail⟩⟩
      · contradiction
    · rename_i x y ha _
      cases hr
      split at ha
      · obtain ⟨b, c, ht, he, hz⟩ := findSomeIf_ok ha
        cases hz
        exact (chainFrom_cons edge prior x [y]).mpr
          ⟨(Bool.and_eq_true_iff.mp ht).2, he, List.isChain_singleton _⟩
      · contradiction
    · split at hr
      · rename_i x hx
        cases hr
        have ht := List.find?_some hx
        obtain ⟨hboth, hright'⟩ := Bool.and_eq_true_iff.mp ht
        exact (chainFrom_cons edge prior x rest).mpr
          ⟨(Bool.and_eq_true_iff.mp hboth).2, hright', htail⟩
      · dsimp only at hr
        split at hr
        · rename_i x y hi
          cases hr
          obtain ⟨b, hb, hi'⟩ := Option.bind_eq_some_iff.mp hi
          obtain ⟨u, v, hau, huv_vb, huv⟩ := findSomeIf_ok hi'
          cases huv
          obtain ⟨huv, hvb⟩ := Bool.and_eq_true_iff.mp huv_vb
          have hv : Chain edge (y :: rest) :=
            (chainFrom_cons edge none y rest).mpr ⟨rfl, by simpa [hb] using hvb, htail⟩
          exact (chainFrom_cons edge prior a (x :: y :: rest)).mpr
            ⟨hleft, hau, List.isChain_cons_cons.mpr ⟨huv, hv⟩⟩
        · obtain ⟨zs, hz, rfl⟩ := Option.map_eq_some_iff.mp hr
          have hstart : chainFrom edge (some a) rest :=
            (chainFrom_cons edge none a rest).mpr ⟨rfl, hright, htail⟩
          have ht := ih (some a) hstart hz
          cases prior with
          | none => exact ht
          | some p => exact List.isChain_cons_cons.mpr ⟨hleft, ht⟩

private theorem saturatePivots_ok (tie : PenTiePolicy) (edge : Edge P)
    (allPivots : List (LocalFractal P)) (fuel : Nat)
    (xs : List (LocalFractal P)) (hc : Chain edge xs) :
    Chain edge (penPivots.saturatePivots tie edge allPivots fuel xs) := by
  induction fuel generalizing xs with
  | zero => exact hc
  | succ fuel ih =>
    rw [penPivots.saturatePivots]
    split
    · exact hc
    · rename_i ys hr
      exact ih ys (penRepair_ok tie edge allPivots none xs hc hr)

theorem penPivots_chain (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    (penPivots r bars tie).IsChain (ValidPenPair r bars) := by
  let edge := fun a b => decide (ValidPenPair r bars a b)
  have hc := saturatePivots_ok tie edge (scanLocalFractals bars)
    (2 * (scanLocalFractals bars).length ^ 2 + 1) _ (online_chain edge (scanLocalFractals bars))
  exact hc.imp (fun _ _ h => of_decide_eq_true h)

private theorem connectPivots_head (a : RetainedFractal P) (xs : List (LocalFractal P))
    (p : Pen P) (h : (connectPivots a xs).head? = some p) : p.start = a := by
  cases xs with
  | nil => simp [connectPivots] at h
  | cons b bs =>
    rw [connectPivots] at h
    split at h
    · cases h
      rfl
    · contradiction

private theorem connectPivots_links (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    (connectPivots a xs).IsChain links := by
  induction xs generalizing a with
  | nil => exact List.IsChain.nil
  | cons b bs ih =>
    rw [connectPivots]
    split
    · rename_i hab
      let next : RetainedFractal P := ⟨b, some a.pivot, by simpa using hab⟩
      change List.IsChain links (⟨a, next, rfl⟩ :: connectPivots next bs)
      apply (ih next).cons
      intro p hp
      have h := connectPivots_head next bs p (Option.mem_def.mp hp)
      exact congrArg RetainedFractal.pivot h.symm
    · exact List.IsChain.nil

theorem parsePens_T2_preconditions (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy) :
    (parsePens r bars tie).IsChain links ∧ ∀ d : Dir, geometry d (parsePens r bars tie) := by
  have hc := penPivots_chain r bars tie
  unfold parsePens
  generalize penPivots r bars tie = pivots at hc ⊢
  cases pivots
  · exact ⟨List.IsChain.nil, by simp [geometry]⟩
  · exact ⟨connectPivots_links _ _, fun d p hp hd =>
      forward_fits d p hd (connected_valid_forward r bars _ _ hc p hp)⟩

theorem parsePens_T2 (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
    (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hs : (f :: xs) <:+: parsePens r bars tie) (hr : f.dir ≠ d) :
    observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs := by
  obtain ⟨hc, hg⟩ := parsePens_T2_preconditions r bars tie
  exact T2 d f xs i j (hc.infix hs) (fun p hp => hg d p (hs.sublist.subset hp)) hr

private theorem follows_of_links {p q : Pen P} (h : links p q) : follows p q := by
  have he : p.stop.pivot = q.start.pivot := h
  have hk := (p.stop.separated p.start.pivot (by simp [p.linked])).1
  rw [he] at hk
  refine ⟨?_, he⟩
  cases hp : p.start.pivot.kind <;> cases hq : q.start.pivot.kind <;> simp_all [Pen.dir]

theorem parsePens_follows (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    (parsePens r bars tie).IsChain follows :=
  (parsePens_T2_preconditions r bars tie).1.imp (fun _ _ h => follows_of_links h)

theorem parsePens_T1 (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)
    (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hs : (f :: xs) <:+: parsePens r bars tie) (hr : f.dir ≠ d) :
    observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs :=
  T1 d f xs i j ((parsePens_follows r bars tie).infix hs) hr

#print axioms head_mem_of_some
#print axioms stack_head_ok
#print axioms stack_cons_ok
#print axioms linkPivot_ok
#print axioms rewindPivots_ok
#print axioms getD_ok
#print axioms stepPivots_ok
#print axioms online_chain
#print axioms chainFrom_cons
#print axioms findSomeIf_ok
#print axioms penRepair_ok
#print axioms saturatePivots_ok
#print axioms penPivots_chain
#print axioms connectPivots_head
#print axioms connectPivots_links
#print axioms parsePens_T2_preconditions
#print axioms parsePens_T2
#print axioms follows_of_links
#print axioms parsePens_follows
#print axioms parsePens_T1

end FM33
