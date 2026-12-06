module

public import Chan.Defs.Base.Instance

/-!
# 取笔管线到线段前提的主干核心桥（仅依赖主干 `Chan.Defs.Base.Instance`）

本模块在不修改任何主干文件、不引入任何研究模块的前提下，直接对主干 `Chan.Defs.Base` 证明：
1. **A 项（共端与交替）**：对任意宇宙 `P : Type u`、任意 `[LinearOrder P]`、任意取笔规则 `r : PenRule`、
   任意破平策略 `tie : PenTiePolicy` 及任意合并 K 线列 `bars : List (MergedBar P)`（特别包含任意
   `policy : InitIncludePolicy` 经 `klineNormalize policy xs` 所得序列），`parsePens r bars tie`
   恒满足相邻共端 `p.stop.pivot = q.start.pivot` 及方向交替 `p.dir ≠ q.dir`。
2. **B 项（`penPivots` 满足 `ValidPenPair` 链与双向几何）**：对任意 `r`、`bars`、`tie`
   （无需 `IsInclusionFree bars` 或价位互异等附加前提），`penPivots r bars tie` 恒满足
   `IsChain (ValidPenPair r bars)`；由此推出 `connectPivots` 不发生截断，且 `parsePens r bars tie`
   中每一笔均满足严格顺向推进 `advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true`
   与双向几何包络对齐。
3. **D 项（主干起点越界与默认起点）**：对任意 `cfg`、`pens`、`start`，当 `pens.length ≤ start`
   （特别含 `start > pens.length`）时 `segmentTrace cfg pens start = []` 且
   `parseSegments cfg pens start = ⟨[], .nil⟩`；默认 `start = 0` 恒满足 `0 ≤ pens.length`。
-/

@[expose] public section

namespace ChanExplore.PenBridgeCore

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：`List.IsChain` 辅助引理 -/

private theorem isChain_append_singleton {α : Type _} {R : α → α → Prop}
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

private theorem isChain_cons_of_head {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α}
    (hhead : ∀ h ∈ xs.head?, R a h) (hxs : xs.IsChain R) :
    (a :: xs).IsChain R := by
  cases xs with
  | nil => exact List.isChain_singleton a
  | cons b bs =>
    exact List.isChain_cons_cons.mpr ⟨hhead b (by simp), hxs⟩

private theorem head_rel_of_isChain_cons {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α} (h : (a :: xs).IsChain R) :
    ∀ b ∈ xs.head?, R a b := by
  cases xs with
  | nil => simp
  | cons b bs =>
    intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (List.isChain_cons_cons.mp h).1

private theorem isChain_tail_of_cons {α : Type _} {R : α → α → Prop}
    {a : α} {xs : List α} (h : (a :: xs).IsChain R) :
    xs.IsChain R := by
  cases xs with
  | nil => exact .nil
  | cons b bs => exact (List.isChain_cons_cons.mp h).2

private theorem option_all_eq_true_iff {α : Type _} {o : Option α} {p : α → Bool} :
    o.all p = true ↔ ∀ a ∈ o, p a = true := by
  cases o <;> simp

/-! ## 第二部分：A 项（共端与方向交替） -/

/-- `connectPivots` 对任意首分型与任意后续分型表构造的笔列恒满足相邻共端。 -/
theorem connectPivots_isChain_links (a : RetainedFractal P) (xs : List (LocalFractal P)) :
    (connectPivots a xs).IsChain (fun p q => p.stop.pivot = q.start.pivot) := by
  induction xs generalizing a with
  | nil => simp [connectPivots]
  | cons b bs ih =>
    by_cases h : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first
    · simp only [connectPivots, dite_eq_left h]
      have htail := ih ⟨b, some a.pivot, by simpa using h⟩
      cases bs with
      | nil => simp [connectPivots]
      | cons c cs =>
        by_cases h2 : b.kind ≠ c.kind ∧ b.first + 3 ≤ c.first
        · simp only [connectPivots, dite_eq_left h2] at htail ⊢
          exact List.isChain_cons_cons.mpr ⟨rfl, htail⟩
        · simp [connectPivots, dite_eq_right h2]
    · simp [connectPivots, dite_eq_right h]

/-- 任意两笔若相邻共端，必方向相反（由终点分型携带的异性证书直接得出）。 -/
theorem pen_dir_ne_of_link {p q : Pen P} (hlink : p.stop.pivot = q.start.pivot) :
    p.dir ≠ q.dir := by
  have hsep : p.start.pivot.kind ≠ p.stop.pivot.kind :=
    (p.stop.separated p.start.pivot p.linked).1
  rw [hlink] at hsep
  unfold Pen.dir
  cases h1 : p.start.pivot.kind <;> cases h2 : q.start.pivot.kind <;> simp_all

/-- 主干 `parsePens` 对任意取笔规则、任意合并 K 线列与任意破平策略，输出恒为共端链。 -/
theorem parsePens_isChain_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain (fun p q => p.stop.pivot = q.start.pivot) := by
  unfold parsePens
  cases penPivots r bars tie with
  | nil => exact .nil
  | cons f fs => exact connectPivots_isChain_links ⟨f, none, by simp⟩ fs

/-- 主干 `parsePens` 的输出同时满足相邻方向交替且共端。 -/
theorem parsePens_isChain_dir_links (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot) :=
  (parsePens_isChain_links r bars tie).imp (fun {_ _} h => ⟨pen_dir_ne_of_link h, h⟩)

/-- 经 `klineNormalize` 处理后的任意原始 K 线序列，`parsePens` 输出恒为共端链（涵盖所有包含策略、取笔规则与破平策略）。 -/
theorem parsePens_klineNormalize_isChain_links (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r (klineNormalize policy xs) tie).IsChain (fun p q => p.stop.pivot = q.start.pivot) :=
  parsePens_isChain_links r (klineNormalize policy xs) tie

/-! ## 第三部分：B 项核心（`penPivots` 的通用 `edge`-链不变式与 `ValidPenPair` 链定理） -/

private abbrev EdgeRel (edge : LocalFractal P → LocalFractal P → Bool)
    (a b : LocalFractal P) : Prop :=
  edge a b = true

private abbrev MemberChain (edge : LocalFractal P → LocalFractal P → Bool)
    (m : LocalFractal P × List (LocalFractal P)) : Prop :=
  (m.1 :: m.2).reverse.IsChain (EdgeRel edge)

private abbrev ClusterChain (edge : LocalFractal P → LocalFractal P → Bool)
    (c : PenPivotCluster P) : Prop :=
  ∀ m ∈ c.first :: c.laterRev, MemberChain edge m

private abbrev StackChain (edge : LocalFractal P → LocalFractal P → Bool)
    (stack : List (PenPivotCluster P)) : Prop :=
  ∀ c ∈ stack, ClusterChain edge c

private theorem linkPivot_preserves (edge : LocalFractal P → LocalFractal P → Bool)
    (prior : Option (PenPivotCluster P)) (x : LocalFractal P)
    (m : LocalFractal P × List (LocalFractal P))
    (hprior : ∀ c ∈ prior, ClusterChain edge c)
    (hlink : penPivots.linkPivot edge prior x = some m) :
    MemberChain edge m := by
  cases prior with
  | none =>
    simp only [penPivots.linkPivot, Option.some.injEq] at hlink
    subst hlink
    simp [MemberChain]
  | some a =>
    have ha : ClusterChain edge a := hprior a (by simp)
    simp only [penPivots.linkPivot, Option.map_eq_some_iff] at hlink
    obtain ⟨⟨u, pref⟩, hhead, hm⟩ := hlink
    subst hm
    have hmem_filt : (u, pref) ∈ (a.first :: a.laterRev).filter (fun p => edge p.1 x) :=
      List.mem_of_head? hhead
    rw [List.mem_filter] at hmem_filt
    obtain ⟨hmem_a, hedge⟩ := hmem_filt
    have hchain : (pref.reverse ++ [u]).IsChain (EdgeRel edge) := by
      simpa [MemberChain] using ha (u, pref) hmem_a
    have hres : (pref.reverse ++ [u, x]).IsChain (EdgeRel edge) :=
      isChain_append_singleton hchain hedge
    simpa [MemberChain, List.reverse_cons, List.append_assoc] using hres

private theorem rewindPivots_preserves (edge : LocalFractal P → LocalFractal P → Bool)
    (x : LocalFractal P) :
    ∀ (stack stack' : List (PenPivotCluster P)),
      StackChain edge stack →
      penPivots.rewindPivots edge x stack = some stack' →
      StackChain edge stack' := by
  intro stack
  induction hn : stack.length using Nat.strong_induction_on generalizing stack with
  | ind n ih =>
    intro stack' hstack hrew
    cases stack with
    | nil =>
      rw [penPivots.rewindPivots] at hrew
      cases hrew
    | cons p rest =>
      rw [penPivots.rewindPivots.eq_def] at hrew
      dsimp only at hrew
      by_cases hbet : penPivots.betterExtreme x p.first.1 = true
      · simp only [hbet, ↓reduceIte] at hrew
        cases hlk : penPivots.linkPivot edge rest.head? x with
        | some m =>
          simp only [hlk, Option.some.injEq] at hrew
          subst hrew
          have hprior : ∀ c ∈ rest.head?, ClusterChain edge c := by
            intro c hc
            exact hstack c (List.mem_cons_of_mem p (List.mem_of_head? hc))
          have hm : MemberChain edge m := linkPivot_preserves edge rest.head? x m hprior hlk
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu
            exact hm
          · exact hstack c (List.mem_cons_of_mem p hmem)
        | none =>
          simp only [hlk] at hrew
          cases rest with
          | nil =>
            simp at hrew
          | cons q earlier =>
            have hlt : earlier.length < n := by
              simp only [List.length_cons] at hn
              omega
            have hearlier : StackChain edge earlier := by
              intro c hc
              exact hstack c (List.mem_cons_of_mem p (List.mem_cons_of_mem q hc))
            exact ih earlier.length hlt earlier rfl stack' hearlier hrew
      · simp [hbet] at hrew

private theorem stepPivots_preserves (edge : LocalFractal P → LocalFractal P → Bool)
    (stack : List (PenPivotCluster P)) (x : LocalFractal P)
    (hstack : StackChain edge stack) :
    StackChain edge (penPivots.stepPivots edge stack x) := by
  cases stack with
  | nil =>
    simp only [penPivots.stepPivots]
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    intro m hm
    simp only [List.mem_singleton] at hm
    subst hm
    simp [MemberChain]
  | cons a rest =>
    simp only [penPivots.stepPivots]
    by_cases heq : penPivots.equalExtreme x a.first.1 = true
    · simp only [heq, ↓reduceIte]
      cases hlk : penPivots.linkPivot edge rest.head? x with
      | none => exact hstack
      | some m =>
        have hprior : ∀ c ∈ rest.head?, ClusterChain edge c := by
          intro c hc
          exact hstack c (List.mem_cons_of_mem a (List.mem_of_head? hc))
        have hm : MemberChain edge m := linkPivot_preserves edge rest.head? x m hprior hlk
        have ha : ClusterChain edge a := hstack a (by simp)
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact ha a.first (by simp)
          · rcases List.mem_cons.mp hu' with rfl | hu''
            · exact hm
            · exact ha u (List.mem_cons_of_mem _ hu'')
        · exact hstack c (List.mem_cons_of_mem a hmem)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hkind : x.kind = a.first.1.kind
      · simp only [hkind, ↓reduceIte]
        cases hrew : penPivots.rewindPivots edge x (a :: rest) with
        | none => exact hstack
        | some s' => exact rewindPivots_preserves edge x (a :: rest) s' hstack hrew
      · simp only [hkind, ↓reduceIte]
        cases hlk : penPivots.linkPivot edge (some a) x with
        | some m =>
          have hprior : ∀ c ∈ some a, ClusterChain edge c := by
            intro c hc
            simp only [Option.mem_def, Option.some.injEq] at hc
            subst hc
            exact hstack a (by simp)
          have hm : MemberChain edge m := linkPivot_preserves edge (some a) x m hprior hlk
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            subst hu
            exact hm
          · exact hstack c hmem
        | none =>
          cases hrew : penPivots.rewindPivots edge x rest with
          | none => exact hstack
          | some s' =>
            have hrest : StackChain edge rest := fun c hc => hstack c (List.mem_cons_of_mem a hc)
            exact rewindPivots_preserves edge x rest s' hrest hrew

private theorem foldl_stepPivots_preserves (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) (stack : List (PenPivotCluster P))
    (hstack : StackChain edge stack) :
    StackChain edge (allPivots.foldl (penPivots.stepPivots edge) stack) := by
  induction allPivots generalizing stack with
  | nil => exact hstack
  | cons x xs ih =>
    exact ih (penPivots.stepPivots edge stack x) (stepPivots_preserves edge stack x hstack)

private theorem penRepair_preserves (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P))
      (ys : List (LocalFractal P)),
      xs.IsChain (EdgeRel edge) →
      (∀ p ∈ prior, ∀ h ∈ xs.head?, EdgeRel edge p h) →
      penPivots.penRepair tie edge allPivots prior xs = some ys →
      ys.IsChain (EdgeRel edge) ∧ (∀ p ∈ prior, ∀ h ∈ ys.head?, EdgeRel edge p h) := by
  intro xs
  induction xs with
  | nil =>
    intro prior ys _ _ hrep
    simp [penPivots.penRepair] at hrep
  | cons a rest ih =>
    intro prior ys hxs hprior hrep
    have hrest : rest.IsChain (EdgeRel edge) := isChain_tail_of_cons hxs
    have ha_next : ∀ b ∈ rest.head?, EdgeRel edge a b := head_rel_of_isChain_cons hxs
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
      rw [hprior_none] at hprep
      simp only [Option.isNone_none, ↓reduceIte] at hprep
      obtain ⟨z, _, hz⟩ := List.exists_of_findSome?_eq_some hprep
      by_cases hcond : (penPivots.equalExtreme z a && rest.head?.all (edge z ·)) = true
      · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
        obtain ⟨u, hfind, hpair⟩ := hz
        cases hpair
        have hxy : EdgeRel edge x y := List.find?_some (p := fun u => edge u y) hfind
        have hy_next : ∀ b ∈ rest.head?, EdgeRel edge y b :=
          option_all_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).2
        have hchain_y : (y :: rest).IsChain (EdgeRel edge) := isChain_cons_of_head hy_next hrest
        refine ⟨List.isChain_cons_cons.mpr ⟨hxy, hchain_y⟩, ?_⟩
        rw [hprior_none]
        simp
      · simp [hcond] at hz
    | none =>
      cases append with
      | some xy =>
        rcases xy with ⟨x, y⟩
        simp only [Option.some.injEq] at hrep
        subst hrep
        by_cases hnext_none : rest.head?.isNone = true
        · simp only [hnext_none, ↓reduceIte] at happ
          obtain ⟨z, _, hz⟩ := List.exists_of_findSome?_eq_some happ
          by_cases hcond : (penPivots.equalExtreme z a && prior.all (edge · z)) = true
          · simp only [hcond, ↓reduceIte, Option.map_eq_some_iff] at hz
            obtain ⟨v, hfind, hpair⟩ := hz
            cases hpair
            have hxy : EdgeRel edge x y := List.find?_some hfind
            have hprior_x : ∀ p ∈ prior, EdgeRel edge p x :=
              option_all_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).2
            refine ⟨List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩, ?_⟩
            intro p hp h hh
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
            subst hh
            exact hprior_x p hp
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
          have hcond := List.find?_some hfind
          simp only [Bool.and_eq_true] at hcond
          have hprior_x : ∀ p ∈ prior, EdgeRel edge p x :=
            option_all_eq_true_iff.mp hcond.1.2
          have hx_next : ∀ b ∈ rest.head?, EdgeRel edge x b :=
            option_all_eq_true_iff.mp hcond.2
          refine ⟨isChain_cons_of_head hx_next hrest, ?_⟩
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
            | nil =>
              simp at hins
            | cons b bs =>
              simp only [List.head?_cons, Option.bind_some] at hins
              obtain ⟨u, _, hu⟩ := List.exists_of_findSome?_eq_some hins
              by_cases hau : edge a u = true
              · simp only [hau, ↓reduceIte, Option.map_eq_some_iff] at hu
                obtain ⟨v, hfind_v, hpair⟩ := hu
                cases hpair
                have huv_vb := List.find?_some hfind_v
                simp only [Bool.and_eq_true] at huv_vb
                have hchain : (a :: x :: y :: b :: bs).IsChain (EdgeRel edge) :=
                  List.isChain_cons_cons.mpr ⟨hau,
                    List.isChain_cons_cons.mpr ⟨huv_vb.1,
                      List.isChain_cons_cons.mpr ⟨huv_vb.2, hrest⟩⟩⟩
                refine ⟨hchain, ?_⟩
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
            obtain ⟨hrest'_chain, ha_rest'⟩ := ih (some a) rest' hrest hprior_some hrec
            have ha_head' : ∀ h ∈ rest'.head?, EdgeRel edge a h := fun h hh => ha_rest' a (by simp) h hh
            refine ⟨isChain_cons_of_head ha_head' hrest'_chain, ?_⟩
            intro p hp h hh
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh
            subst hh
            exact hprior_a p hp

private theorem saturatePivots_preserves (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) :
    ∀ (fuel : Nat) (xs : List (LocalFractal P)),
      xs.IsChain (EdgeRel edge) →
      (penPivots.saturatePivots tie edge allPivots fuel xs).IsChain (EdgeRel edge) := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hxs
    simpa [penPivots.saturatePivots] using hxs
  | succ f ih =>
    intro xs hxs
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie edge allPivots none xs with
    | none => exact hxs
    | some ys =>
      have hys := (penRepair_preserves tie edge allPivots xs none ys hxs (by simp) hrep).1
      exact ih ys hys

/-- **核心桥定理一**：对任意取笔规则 `r`、任意合并 K 线序列 `bars` 与任意破平策略 `tie`
（无需无包含前提或价位互异），`penPivots r bars tie` 输出的分型列恒为 `ValidPenPair r bars` 链。 -/
theorem penPivots_isChain_validPenPair (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r bars tie).IsChain (ValidPenPair r bars) := by
  unfold penPivots
  dsimp only
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  let allPivots := scanLocalFractals bars
  let stack := allPivots.foldl (penPivots.stepPivots edge) []
  have hstack : StackChain edge stack :=
    foldl_stepPivots_preserves edge allPivots [] (by intro c hc; simp at hc)
  have hinit : ((stack.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []).IsChain (EdgeRel edge) := by
    cases hst : stack with
    | nil => simp
    | cons c cs =>
      have hc : ClusterChain edge c := hstack c (by simp [hst])
      simpa [MemberChain, Option.getD] using hc c.first (by simp)
  have hsat :
      (penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1)
        ((stack.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD [])).IsChain (EdgeRel edge) :=
    saturatePivots_preserves tie edge allPivots _ _ hinit
  exact hsat.imp (fun {_ _} h => decide_eq_true_eq.mp h)

/-- 经 `klineNormalize` 处理后的任意 K 线序列，`penPivots` 输出恒为 `ValidPenPair` 链。 -/
theorem penPivots_klineNormalize_isChain_validPenPair (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    (penPivots r (klineNormalize policy xs) tie).IsChain (ValidPenPair r (klineNormalize policy xs)) :=
  penPivots_isChain_validPenPair r (klineNormalize policy xs) tie

/-! ## 第四部分：由 `ValidPenPair` 导出不截断、顺向严格推进与双向几何 -/

/-- 最小几何前提引理：只需两端异性（`a.kind ≠ b.kind`）与中根区间严格单调（顶中根 `strictUp` 于底中根），
结合 `Bar.ordered` 即得笔严格顺向推进（顶高严大于底低）。不需要跨度、分型分离或中间 K 线约束。 -/
theorem advances_of_kind_ne_middle_strictUp (p : Pen P)
    (hkind : p.start.pivot.kind ≠ p.stop.pivot.kind)
    (hmid : if p.start.pivot.kind = .bottom
      then p.start.pivot.middle.range.strictUp p.stop.pivot.middle.range
      else p.stop.pivot.middle.range.strictUp p.start.pivot.middle.range) :
    advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true := by
  cases ha : p.start.pivot.kind <;> cases hb : p.stop.pivot.kind
  · exact absurd (ha.trans hb.symm) hkind
  · simp only [ha, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hmid
    have hlt : p.stop.pivot.middle.range.lo < p.start.pivot.middle.range.hi :=
      lt_of_lt_of_le hmid.1 p.start.pivot.middle.range.ordered
    simp [Pen.dir, LocalFractal.extreme, advances, ha, hb, hlt]
  · simp only [ha, ↓reduceIte, Bar.strictUp] at hmid
    have hlt : p.start.pivot.middle.range.lo < p.stop.pivot.middle.range.hi :=
      lt_of_lt_of_le hmid.1 p.stop.pivot.middle.range.ordered
    simp [Pen.dir, LocalFractal.extreme, advances, ha, hb, hlt]
  · exact absurd (ha.trans hb.symm) hkind

/-- 由完整 `ValidPenPair` 推出单笔严格顺向推进。 -/
theorem validPenPair_advances (r : PenRule) (bars : List (MergedBar P)) (p : Pen P)
    (h : ValidPenPair r bars p.start.pivot p.stop.pivot) :
    advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true :=
  advances_of_kind_ne_middle_strictUp p h.1 h.2.2.2.2.1

/-- 若分型列是 `ValidPenPair` 链，则 `connectPivots` 不发生截断且每笔均严格顺向推进。 -/
theorem connectPivots_advances_and_length (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (xs : List (LocalFractal P))
    (h : (a.pivot :: xs).IsChain (ValidPenPair r bars)) :
    (∀ p ∈ connectPivots a xs, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) ∧
    (connectPivots a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => simp [connectPivots]
  | cons b bs ih =>
    obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
    have hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first := ⟨hab.1, hab.2.1⟩
    simp only [connectPivots, dite_eq_left hsep]
    have ⟨hrec_adv, hrec_len⟩ := ih ⟨b, some a.pivot, by simpa using hsep⟩ htail
    refine ⟨?_, by simp [hrec_len]⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact validPenPair_advances r bars _ hab
    · exact hrec_adv p hmem

/-- **核心桥定理二**：对任意取笔规则 `r`、任意合并 K 线列 `bars` 与任意破平策略 `tie`，
`parsePens r bars tie` 输出的每一笔均严格顺向推进。 -/
theorem parsePens_advances (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ p ∈ parsePens r bars tie, advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true := by
  unfold parsePens
  have hch := penPivots_isChain_validPenPair r bars tie
  cases hp : penPivots r bars tie with
  | nil => simp
  | cons f fs =>
    rw [hp] at hch
    exact (connectPivots_advances_and_length r bars ⟨f, none, by simp⟩ fs hch).1

/-- `connectPivots` 在 `penPivots` 输出上永不截断：笔数恒等于保留分型数减一。 -/
theorem parsePens_length_eq (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    (parsePens r bars tie).length = (penPivots r bars tie).length - 1 := by
  unfold parsePens
  have hch := penPivots_isChain_validPenPair r bars tie
  cases hp : penPivots r bars tie with
  | nil => simp
  | cons f fs =>
    rw [hp] at hch
    have hlen := (connectPivots_advances_and_length r bars ⟨f, none, by simp⟩ fs hch).2
    simp [hlen]

/-- 严格顺向推进直接给出双向几何包络对齐（反方向笔的近端等于起点极值、远端等于终点极值）。 -/
theorem bidirectional_fits_of_advances (d' : Dir) (p : Pen P) (hd : p.dir ≠ d')
    (hadv : advances p.dir p.start.pivot.extreme p.stop.pivot.extreme = true) :
    (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
    (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme := by
  cases hpd : p.dir <;> cases d'
  · exact absurd hpd hd
  · simp only [hpd, advances, ↓reduceIte, decide_eq_true_eq] at hadv
    have hle : p.start.pivot.extreme ≤ p.stop.pivot.extreme := le_of_lt hadv
    simp [Pen.range, min_eq_left hle, max_eq_right hle]
  · simp only [hpd, advances, reduceCtorEq, ↓reduceIte, decide_eq_true_eq] at hadv
    have hle : p.stop.pivot.extreme ≤ p.start.pivot.extreme := le_of_lt hadv
    simp [Pen.range, min_eq_right hle, max_eq_left hle]
  · exact absurd hpd hd

/-- **核心桥定理三（纯主干双向几何）**：对任意取笔规则 `r`、任意合并 K 线列 `bars` 与任意破平策略 `tie`，
`parsePens r bars tie` 输出恒满足两方向的反向笔几何对齐。 -/
theorem parsePens_bidirectional_fits (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    ∀ (d' : Dir), ∀ p ∈ parsePens r bars tie, p.dir ≠ d' →
      (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
      (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme := by
  intro d' p hp hd
  exact bidirectional_fits_of_advances d' p hd (parsePens_advances r bars tie p hp)

/-- 经 `klineNormalize` 处理后的任意原始 K 线列，`parsePens` 恒满足双向几何对齐（涵盖全部 `policy`、`r`、`tie`）。 -/
theorem parsePens_klineNormalize_bidirectional_fits (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (tie : PenTiePolicy := .preferEarlier) :
    ∀ (d' : Dir), ∀ p ∈ parsePens r (klineNormalize policy xs) tie, p.dir ≠ d' →
      (if d' = .up then p.range.hi else p.range.lo) = p.start.pivot.extreme ∧
      (if d' = .up then p.range.lo else p.range.hi) = p.stop.pivot.extreme :=
  parsePens_bidirectional_fits r (klineNormalize policy xs) tie

/-! ## 第五部分：D 项（主干起点越界与默认起点） -/

/-- 主干 `segmentTrace` 在 `start ≥ pens.length`（特别含 `start > pens.length`）时对任意配置均返回空列。 -/
theorem segmentTrace_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    segmentTrace cfg pens start = [] := by
  unfold segmentTrace
  have hdrop : pens.drop start = [] := List.drop_eq_nil_iff.mpr hle
  simp [hdrop, segmentTrace.walk]

/-- 主干 `parseSegments` 在 `start ≥ pens.length` 时对任意配置均返回空交替列。 -/
theorem parseSegments_eq_nil_of_le (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat)
    (hle : pens.length ≤ start) :
    parseSegments cfg pens start = ⟨[], .nil⟩ := by
  unfold parseSegments
  rw [segmentTrace_eq_nil_of_le cfg pens start hle]
  rfl

/-- 主干 `segmentBase` 在显式起点越界时返回空输出。 -/
theorem segmentBase_eq_nil_of_le (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) (xs : List (Bar P))
    (hle : (parsePens r (klineNormalize policy xs)).length ≤ start) :
    (segmentBase policy r start cfg).build xs = ⟨⟨[], .nil⟩⟩ := by
  simp only [segmentBase]
  rw [parseSegments_eq_nil_of_le cfg _ start hle]

/-- 默认起点 `start = 0` 对任意笔列恒满足 `0 ≤ pens.length`。 -/
theorem default_start_le (pens : List (Pen P)) : 0 ≤ pens.length :=
  Nat.zero_le _

end ChanExplore.PenBridgeCore
