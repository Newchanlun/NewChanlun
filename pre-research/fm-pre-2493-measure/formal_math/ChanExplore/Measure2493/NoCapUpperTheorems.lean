import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.Canonical
import Chan.Defs.Alt.Zigzag
import Chan.Proofs.Fm10bExpandBranch

namespace ChanExplore.NoCapUpper

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch

section OnlineAndDeparture

variable {P : Type _} [LinearOrder P]

/-- 带门控的在线结构化块尾扫描器：按前缀长度 `t = 0 .. xs.length` 取首个命中。 -/
def onlineScanHitWith? (gate : Center P → Nat → Bool) (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × ScanHit P) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    (scanHitWith? gate (xs.take t) seed requireThird).map (fun h => (t, h))

/-- 生产乙方案对应的在线结构化块尾扫描器。 -/
def onlineScanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    Option (Nat × ScanHit P) :=
  onlineScanHitWith? gateB xs seed req

/-- 默认规则途径二在最大延伸中枢上的离开位置。 -/
def pullbackDep? (xs : List (Seg P)) (seed : Nat) : Option Nat :=
  (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
    z.departureIndex? .up xs <|> z.departureIndex? .down xs

/-- 离线扫描器 `scanHitB?` 给出的无上限离开位置。 -/
def noCapDepOffline? (xs : List (Seg P)) (seed : Nat) : Option Nat :=
  (scanHitB? xs seed false).map (·.k)

/-- 在线扫描器 `onlineScanHitB?` 给出的无上限离开位置。 -/
def noCapDepOnline? (xs : List (Seg P)) (seed : Nat) : Option Nat :=
  (onlineScanHitB? xs seed false).map (fun p => p.2.k)

private theorem findSome?_map_option {α β γ : Type _} (l : List α)
    (f : α → Option β) (g : β → γ) :
    (l.findSome? f).map g = l.findSome? (fun x => (f x).map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : f a <;> simp [List.findSome?, h, ih]

/-- 桥接生产在线扫描器 `firstOnlineBreakOrExpand?` 与 `onlineScanHitB?`。 -/
theorem firstOnlineBreakOrExpandB_eq_onlineScanHitB (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? xs seed req =
      (onlineScanHitB? xs seed req).map (fun p => (p.2.cutEnd, p.2.hasExp)) := by
  unfold firstOnlineBreakOrExpand? onlineScanHitB? onlineScanHitWith?
  rw [findSome?_map_option]
  congr 1
  funext t
  rw [firstBreakOrExpandB_eq_scanHitB]
  unfold scanHitB?
  cases scanHitWith? gateB (xs.take t) seed req <;> rfl

private theorem findSome?_eq_some_minimal {α β : Type _} (l : List α) (f : α → Option β) {b : β}
    (h : l.findSome? f = some b) :
    ∃ l₁ a l₂, l = l₁ ++ a :: l₂ ∧ f a = some b ∧ ∀ x ∈ l₁, f x = none := by
  induction l with
  | nil => simp [List.findSome?] at h
  | cons x xs ih =>
    cases hx : f x with
    | some v =>
      simp [List.findSome?, hx] at h
      subst h
      exact ⟨[], x, xs, rfl, hx, by intro y hy; simp at hy⟩
    | none =>
      simp [List.findSome?, hx] at h
      obtain ⟨l₁, a, l₂, heq, ha, hnone⟩ := ih h
      refine ⟨x :: l₁, a, l₂, by simp [heq], ha, ?_⟩
      intro y hy
      simp at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hnone y hy

private theorem range_split_lt {n a : Nat} {l₁ l₂ : List Nat}
    (h : List.range n = l₁ ++ a :: l₂) :
    a < n ∧ ∀ m < a, m ∈ l₁ := by
  have hmem : a ∈ List.range n := by rw [h]; simp
  have ha : a < n := List.mem_range.mp hmem
  refine ⟨ha, ?_⟩
  intro m hm
  have hm_in : m ∈ List.range n := List.mem_range.mpr (Nat.lt_trans hm ha)
  rw [h] at hm_in
  simp at hm_in
  rcases hm_in with h1 | rfl | h2
  · exact h1
  · omega
  · have hnd := List.pairwise_lt_range (n := n)
    rw [h] at hnd
    have hlt := (List.pairwise_append.mp hnd).2.1
    have := (List.pairwise_cons.mp hlt).1 m h2
    omega

private theorem getElem?_eq_some_lt {α : Type _} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : i < xs.length := by
  by_contra hge
  have : xs[i]? = none := List.getElem?_eq_none (by omega)
  rw [this] at h; cases h

private theorem length_extract_eq {α : Type _} (xs : List α) (i j : Nat) :
    (xs.extract i j).length = min j xs.length - i := by
  simp [List.extract_eq_take_drop]; omega

private theorem mem_takeWhile_pred {α : Type _} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases ha : p a with
    | false => simp [ha] at h
    | true =>
      simp only [List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact ih h

private theorem window?_start_stop {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ j ≤ xs.length ∧ i + 3 ≤ j ∧ xs.extract i j = z.cover := by
  unfold Center.window? at hw
  by_cases hle : j > xs.length
  · simp [hle] at hw
  · simp only [hle, ↓reduceIte] at hw
    cases hex : xs.extract i j with
    | nil => simp [hex] at hw
    | cons a l1 =>
      cases l1 with
      | nil => simp [hex] at hw
      | cons b l2 =>
        cases l2 with
        | nil => simp [hex] at hw
        | cons c tail =>
          simp only [hex] at hw
          split at hw
          · split at hw
            · simp at hw
              subst hw
              have hlen : (a :: b :: c :: tail).length = j - i := by
                rw [← hex, length_extract_eq]; omega
              simp [Center.stop, Center.cover] at hlen ⊢
              omega
            · cases hw
          · cases hw

private theorem center_mem_cover_overlaps {z : Center P} {s : Seg P} (hm : s ∈ z.cover) :
    overlaps z.core s.range := by
  simp only [Center.cover, List.mem_cons] at hm
  rcases hm with rfl | rfl | rfl | hm
  · unfold overlaps Center.core Center.seedBounds
    have h1 : z.a.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.a.range.hi :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    rw [max_eq_left h1, min_eq_left h2]; exact z.seed
  · unfold overlaps Center.core Center.seedBounds
    have h1 : z.b.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.b.range.hi :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    rw [max_eq_left h1, min_eq_left h2]; exact z.seed
  · unfold overlaps Center.core Center.seedBounds
    have h1 : z.c.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
      le_max_right _ _
    have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.c.range.hi :=
      min_le_right _ _
    rw [max_eq_left h1, min_eq_left h2]; exact z.seed
  · exact z.extension s hm

private theorem not_overlaps_of_leavesUp {z : Center P} {s : Seg P} (h : z.leavesUp s) :
    ¬ overlaps z.core s.range := by
  intro ho
  have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans ho (min_le_left _ _))
  exact not_lt_of_ge h1 h

private theorem not_overlaps_of_leavesDown {z : Center P} {s : Seg P} (h : z.leavesDown s) :
    ¬ overlaps z.core s.range := by
  intro ho
  have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans ho (min_le_right _ _))
  exact not_lt_of_ge h1 h

private theorem not_leavesUp_and_leavesDown {z : Center P} {s : Seg P}
    (hu : z.leavesUp s) (hd : z.leavesDown s) : False := by
  have h1 : z.core.lo ≤ z.core.hi := z.core.ordered
  have h2 : s.range.lo ≤ s.range.hi := s.range.ordered
  exact lt_irrefl z.core.hi (lt_trans hu (lt_of_le_of_lt h2 (lt_of_lt_of_le hd h1)))

private theorem thirdShapeAt_props {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (ht : z.thirdShapeAt d xs k = true) :
    xs.extract z.start z.stop = z.cover ∧
    (k + 1 = z.stop ∨ k = z.stop) ∧
    ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧ back.dir = d.flip ∧
      (d = .up → z.leavesUp back) ∧ (d = .down → z.leavesDown back) ∧
      ∃ stopSeg, xs[z.stop]? = some stopSeg ∧
        (d = .up → z.leavesUp stopSeg) ∧ (d = .down → z.leavesDown stopSeg) := by
  unfold Center.thirdShapeAt at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hex, hrest⟩ := ht
  cases hk : xs[k]? with
  | none => simp [hk] at hrest
  | some leave =>
    cases hk1 : xs[k+1]? with
    | none => simp [hk, hk1] at hrest
    | some back =>
      simp only [hk, hk1] at hrest
      cases d with
      | up =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
        obtain ⟨hpos, _, hdir, hlu_back⟩ := hrest
        rcases hpos with h1 | ⟨h2, hlu_leave⟩
        · refine ⟨hex, Or.inl h1, leave, back, rfl, rfl, hdir, (fun _ => hlu_back),
            (fun hc => by cases hc), back, ?_, (fun _ => hlu_back), (fun hc => by cases hc)⟩
          rw [← h1]; exact hk1
        · refine ⟨hex, Or.inr h2, leave, back, rfl, rfl, hdir, (fun _ => hlu_back),
            (fun hc => by cases hc), leave, ?_, (fun _ => hlu_leave), (fun hc => by cases hc)⟩
          rw [← h2]; exact hk
      | down =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
        obtain ⟨hpos, _, hdir, hld_back⟩ := hrest
        rcases hpos with h1 | ⟨h2, hld_leave⟩
        · refine ⟨hex, Or.inl h1, leave, back, rfl, rfl, hdir, (fun hc => by cases hc),
            (fun _ => hld_back), back, ?_, (fun hc => by cases hc), (fun _ => hld_back)⟩
          rw [← h1]; exact hk1
        · refine ⟨hex, Or.inr h2, leave, back, rfl, rfl, hdir, (fun hc => by cases hc),
            (fun _ => hld_back), leave, ?_, (fun hc => by cases hc), (fun _ => hld_leave)⟩
          rw [← h2]; exact hk

private theorem thirdAt_props {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (ht : z.thirdAt d xs k = true) :
    z.start + 3 ≤ k ∧ z.firstShapeIndex? d xs = some k ∧ z.thirdShapeAt d xs k = true := by
  unfold Center.thirdAt at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨hge, hfs⟩ := ht
  have hsh : z.thirdShapeAt d xs k = true := by
    unfold Center.firstShapeIndex? at hfs
    exact List.find?_some hfs
  exact ⟨hge, hfs, hsh⟩

/-- 同一中枢在任意段列上，向上第三类与向下第三类互斥。 -/
theorem thirdAt_dir_exclusive {z : Center P} {xs : List (Seg P)} {k₁ k₂ : Nat}
    (h1 : z.thirdAt .up xs k₁ = true) (h2 : z.thirdAt .down xs k₂ = true) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, s1, hs1, hlu, _⟩ := thirdShapeAt_props (thirdAt_props h1).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, s2, hs2, _, hld⟩ := thirdShapeAt_props (thirdAt_props h2).2.2
  rw [hs1] at hs2
  cases hs2
  exact not_leavesUp_and_leavesDown (hlu rfl) (hld rfl)

/-- `thirdAt` 唯一确定 `departureIndex?`。 -/
theorem departureIndex?_eq_some_of_thirdAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (ht : z.thirdAt d xs k = true) :
    z.departureIndex? d xs = some k := by
  obtain ⟨_, hfs, hsh⟩ := thirdAt_props ht
  obtain ⟨_, hpos, _⟩ := thirdShapeAt_props hsh
  unfold Center.departureIndex?
  have hstop : 1 ≤ z.stop := by
    unfold Center.stop Center.cover; simp; omega
  rcases hpos with h1 | h2
  · have hkm : k = z.stop - 1 := by omega
    subst hkm
    simp [List.find?, ht]
  · subst h2
    have hnot : z.thirdAt d xs (z.stop - 1) = false := by
      cases hc : z.thirdAt d xs (z.stop - 1) with
      | false => rfl
      | true =>
        have hfs' := (thirdAt_props hc).2.1
        rw [hfs] at hfs'
        have : z.stop = z.stop - 1 := Option.some.inj hfs'
        omega
    simp [List.find?, hnot, ht]

/-- `departureIndex?` 返回 `some k` 时等价于 `thirdAt`。 -/
theorem thirdAt_of_departureIndex?_eq_some {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (hd : z.departureIndex? d xs = some k) :
    z.thirdAt d xs k = true := by
  unfold Center.departureIndex? at hd
  exact List.find?_some hd

private theorem take_prefix_takeWhile {α : Type _} (p : α → Bool) (l : List α) (m : Nat)
    (hall : ∀ x ∈ l.take m, p x = true) :
    l.take m <+: l.takeWhile p := by
  induction l generalizing m with
  | nil => simp
  | cons a rest ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have ha : p a = true := hall a (by simp)
      simp only [List.take_succ_cons, List.takeWhile_cons, ha, ↓reduceIte, List.cons_prefix_cons,
        true_and]
      exact ih m' (fun x hx => hall x (by simp [hx]))

private theorem drop_of_window? {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    ∃ rest, xs.drop i = z.a :: z.b :: z.c :: rest ∧ z.more = rest.take (j - i - 3) := by
  obtain ⟨_, _, hjlen, hi3, hex⟩ := window?_start_stop hw
  have h1 : (xs.drop i).take (j - i) = z.a :: z.b :: z.c :: z.more := by
    rw [← List.extract_eq_take_drop]; exact hex
  cases hd : xs.drop i with
  | nil => simp [hd] at h1
  | cons x l1 =>
    cases l1 with
    | nil =>
      rw [hd] at h1
      have : ((x :: []).take (j - i)).length = (z.a :: z.b :: z.c :: z.more).length := congrArg List.length h1
      simp at this; omega
    | cons y l2 =>
      cases l2 with
      | nil =>
        rw [hd] at h1
        have : ((x :: y :: []).take (j - i)).length = (z.a :: z.b :: z.c :: z.more).length := congrArg List.length h1
        simp at this; omega
      | cons w rest =>
        have hji : j - i = (j - i - 3) + 3 := by omega
        rw [hd, hji] at h1
        simp only [List.take_succ_cons, List.cons.injEq] at h1
        obtain ⟨rfl, rfl, rfl, htail⟩ := h1
        exact ⟨rest, rfl, htail.symm⟩

private theorem window?_le_extRun {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    j ≤ i + extRun xs i := by
  obtain ⟨_, _, hjlen, hi3, hex⟩ := window?_start_stop hw
  obtain ⟨rest, hdrop, hmore⟩ := drop_of_window? hw
  unfold extRun
  rw [hdrop]
  simp only [z.seed, ↓reduceDIte]
  let p := fun s : Seg P => decide (overlaps ⟨(Center.seedBounds z.a z.b z.c).1, (Center.seedBounds z.a z.b z.c).2, z.seed⟩ s.range)
  have hall : ∀ s ∈ rest.take (j - i - 3), p s = true := by
    intro s hs
    rw [← hmore] at hs
    exact decide_eq_true (z.extension s hs)
  have hpref := take_prefix_takeWhile p rest (j - i - 3) hall
  have hle_tw : (rest.take (j - i - 3)).length ≤ (rest.takeWhile p).length := hpref.length_le
  dsimp only [p] at hle_tw
  have hlen_more : (rest.take (j - i - 3)).length = j - i - 3 := by
    rw [← hmore]
    have : z.cover.length = j - i := by rw [← hex, length_extract_eq]; omega
    simp [Center.cover] at this; omega
  omega

private theorem extRun_elem_overlaps {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) (hlt : j < i + extRun xs i) :
    ∃ s, xs[j]? = some s ∧ overlaps z.core s.range := by
  obtain ⟨_, _, hjlen, hi3, _⟩ := window?_start_stop hw
  obtain ⟨rest, hdrop, _⟩ := drop_of_window? hw
  unfold extRun at hlt
  rw [hdrop] at hlt
  simp only [z.seed, ↓reduceDIte] at hlt
  let p := fun s : Seg P => decide (overlaps ⟨(Center.seedBounds z.a z.b z.c).1, (Center.seedBounds z.a z.b z.c).2, z.seed⟩ s.range)
  have hidx_lt : j - i - 3 < (rest.takeWhile p).length := by dsimp only [p]; omega
  set elem := (rest.takeWhile p)[j - i - 3]
  have hmem_tw : elem ∈ rest.takeWhile p := List.getElem_mem hidx_lt
  have hp_true : p elem = true := mem_takeWhile_pred hmem_tw
  have hpref : rest.takeWhile p <+: rest := List.takeWhile_prefix p
  obtain ⟨suf, hsuf⟩ := hpref
  have hget_rest : rest[j - i - 3]? = some elem := by
    rw [← hsuf, List.getElem?_append_left hidx_lt]
    exact List.getElem?_eq_getElem hidx_lt
  have hget_xs : xs[j]? = some elem := by
    have h2 : (xs.drop i)[j - i]? = xs[j]? := by
      rw [List.getElem?_drop]; congr 1; omega
    rw [← h2, hdrop]
    have h3 : j - i = (j - i - 3) + 3 := by omega
    rw [h3]
    exact hget_rest
  exact ⟨elem, hget_xs, of_decide_eq_true hp_true⟩

/-- 途径二中的 `departureIndex?` 只可能在最大延伸中枢上成立。 -/
theorem departureIndex_requires_maximal {xs : List (Seg P)} {seed j k : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z)
    (hdep : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = some k) :
    j = seed + extRun xs seed := by
  have hle := window?_le_extRun hw
  by_contra hne
  have hlt : j < seed + extRun xs seed := by omega
  obtain ⟨s, hs, hov⟩ := extRun_elem_overlaps hw hlt
  have hstop := (window?_start_stop hw).2.1
  have hdep_dir : z.departureIndex? .up xs = some k ∨ z.departureIndex? .down xs = some k := by
    cases hu : z.departureIndex? .up xs with
    | some v =>
      rw [hu] at hdep
      change some v = some k at hdep
      exact Or.inl hdep
    | none =>
      rw [hu] at hdep
      exact Or.inr hdep
  rcases hdep_dir with hu | hd
  · have ht := thirdAt_of_departureIndex?_eq_some hu
    obtain ⟨_, _, _, _, _, _, _, _, _, s', hs', hlu, _⟩ := thirdShapeAt_props (thirdAt_props ht).2.2
    rw [hstop, hs] at hs'; cases hs'
    exact not_overlaps_of_leavesUp (hlu rfl) hov
  · have ht := thirdAt_of_departureIndex?_eq_some hd
    obtain ⟨_, _, _, _, _, _, _, _, _, s', hs', _, hld⟩ := thirdShapeAt_props (thirdAt_props ht).2.2
    rw [hstop, hs] at hs'; cases hs'
    exact not_overlaps_of_leavesDown (hld rfl) hov

private theorem scanStep_cases {gate : Center P → Nat → Bool} {xs : List (Seg P)} {z : Center P}
    {req : Bool} {k : Nat} {hit : ScanHit P}
    (hs : scanStep gate xs z req k = some hit) :
    ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
      hit.z = z ∧ hit.k = k ∧ hit.side = back.dir.flip ∧
      ((hit.branch = .viaThird ∧ z.thirdAt hit.side xs k = true ∧
          hit.hasExp = hasExpansionAfter xs z k) ∨
       (hit.branch = .viaExpand ∧ z.thirdAt hit.side xs k = false ∧
          req = false ∧ gate z k = true ∧ hasExpansionAfter xs z k = true ∧ hit.hasExp = true)) := by
  unfold scanStep at hs
  cases hk : xs[k]? with
  | none => simp [hk] at hs
  | some leave =>
    cases hk1 : xs[k+1]? with
    | none => simp [hk, hk1] at hs
    | some back =>
      simp only [hk, hk1, bind, Option.bind] at hs
      cases ht : z.thirdAt back.dir.flip xs k with
      | true =>
        simp only [ht, ↓reduceIte] at hs
        cases hs
        exact ⟨leave, back, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, ht, rfl⟩⟩
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
        simp at hs
        obtain ⟨⟨⟨⟨hreq, hgate⟩, _⟩, hexp⟩, rfl⟩ := hs
        exact ⟨leave, back, rfl, rfl, rfl, rfl, rfl,
          Or.inr ⟨rfl, ht, hreq, hgate, hexp, rfl⟩⟩

private theorem scanHitWith?_extract {gate : Center P → Nat → Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitWith? gate xs seed req = some hit) :
    Center.window? xs seed (seed + extRun xs seed) = some hit.z ∧
    (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
    hit.z.stop - 1 ≤ hit.k ∧ hit.k < xs.length ∧
    scanStep gate xs hit.z req hit.k = some hit ∧
    ∀ j, hit.z.stop - 1 ≤ j → j < hit.k → scanStep gate xs hit.z req j = none := by
  unfold scanHitWith? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    simp only [hw, bind, Option.bind] at h
    cases hnx : xs[z.stop]? with
    | none => simp [hnx] at h
    | some next =>
      simp only [hnx] at h
      by_cases hext : z.extendsWith next
      · simp [hext] at h
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨l₁, k, l₂, hsplit, hstep, hnone⟩ := findSome?_eq_some_minimal _ _ h
        obtain ⟨_, _, _, _, hhz, hhk, _, _⟩ := scanStep_cases hstep
        have hzk : z = hit.z ∧ k = hit.k := ⟨hhz.symm, hhk.symm⟩
        obtain ⟨rfl, rfl⟩ := hzk
        have hk_mem : hit.k ∈ (List.range (xs.length - (hit.z.stop - 1))).map ((hit.z.stop - 1) + ·) := by
          rw [hsplit]; simp
        simp only [List.mem_map, List.mem_range] at hk_mem
        obtain ⟨d, hd, hdk⟩ := hk_mem
        refine ⟨rfl, ⟨next, hnx, hext⟩, by omega, by omega, hstep, ?_⟩
        intro j hlo hlt
        apply hnone j
        have hj_mem : j ∈ (List.range (xs.length - (hit.z.stop - 1))).map ((hit.z.stop - 1) + ·) := by
          simp only [List.mem_map, List.mem_range]
          exact ⟨j - (hit.z.stop - 1), by omega, by omega⟩
        rw [hsplit] at hj_mem
        simp only [List.mem_append, List.mem_cons] at hj_mem
        rcases hj_mem with h1 | rfl | h2
        · exact h1
        · omega
        · have hpw : ((List.range (xs.length - (hit.z.stop - 1))).map ((hit.z.stop - 1) + ·)).Pairwise (· < ·) :=
            List.Pairwise.map _ (fun _ _ h => by omega) List.pairwise_lt_range
          rw [hsplit] at hpw
          have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 j h2
          omega

/-- 当 `scanHitB?` 命中 `.viaThird` 时，与途径二 `pullbackDep?` 严格一致。 -/
theorem viaThird_eq_pullbackDep {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitB? xs seed req = some hit) (hb : hit.branch = .viaThird) :
    pullbackDep? xs seed = some hit.k := by
  obtain ⟨hw, _, _, _, hstep, _⟩ := scanHitWith?_extract h
  obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
  rcases hcases with ⟨_, ht, _⟩ | ⟨hcontra, _⟩
  · unfold pullbackDep?
    rw [hw]
    simp only [Option.bind_some]
    cases hs : hit.side with
    | up =>
      rw [hs] at ht
      rw [departureIndex?_eq_some_of_thirdAt ht]
      rfl
    | down =>
      rw [hs] at ht
      have hup_none : hit.z.departureIndex? .up xs = none := by
        cases hu : hit.z.departureIndex? .up xs with
        | none => rfl
        | some k' =>
          exact False.elim (thirdAt_dir_exclusive (thirdAt_of_departureIndex?_eq_some hu) ht)
      rw [hup_none, departureIndex?_eq_some_of_thirdAt ht]
      rfl
  · rw [hb] at hcontra; cases hcontra

/-- 当 `scanHitB?` 命中 `.viaExpand` 时，与途径二 `pullbackDep?` 必然不等。 -/
theorem viaExpand_ne_pullbackDep {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (h : scanHitB? xs seed false = some hit) (hb : hit.branch = .viaExpand) :
    pullbackDep? xs seed ≠ some hit.k := by
  obtain ⟨hw, _, _, _, hstep, _⟩ := scanHitWith?_extract h
  obtain ⟨_, back, _, hk1, _, _, hside, hcases⟩ := scanStep_cases hstep
  rcases hcases with ⟨hcontra, _⟩ | ⟨_, hnt, _, _, _, _⟩
  · rw [hb] at hcontra; cases hcontra
  · intro heq
    unfold pullbackDep? at heq
    rw [hw] at heq
    simp only [Option.bind_some] at heq
    have hdir : hit.z.thirdAt .up xs hit.k = true ∨ hit.z.thirdAt .down xs hit.k = true := by
      cases hu : hit.z.departureIndex? .up xs with
      | some v =>
        rw [hu] at heq; change some v = some hit.k at heq
        cases heq
        exact Or.inl (thirdAt_of_departureIndex?_eq_some hu)
      | none =>
        rw [hu] at heq
        exact Or.inr (thirdAt_of_departureIndex?_eq_some heq)
    rcases hdir with hup | hdn
    · obtain ⟨_, _, _, b', _, hk1', hbd, _⟩ := thirdShapeAt_props (thirdAt_props hup).2.2
      rw [hk1] at hk1'; cases hk1'
      have : hit.side = .up := by rw [hside, hbd]; rfl
      rw [this] at hnt; rw [hup] at hnt; cases hnt
    · obtain ⟨_, _, _, b', _, hk1', hbd, _⟩ := thirdShapeAt_props (thirdAt_props hdn).2.2
      rw [hk1] at hk1'; cases hk1'
      have : hit.side = .down := by rw [hside, hbd]; rfl
      rw [this] at hnt; rw [hdn] at hnt; cases hnt

/-- 若 `pullbackDep? xs seed = some k`，则 `scanHitB? xs seed req` 必非 `none`。 -/
theorem scanHitB?_isSome_of_pullbackDep {xs : List (Seg P)} {seed k : Nat} {req : Bool}
    (hdep : pullbackDep? xs seed = some k) :
    (scanHitB? xs seed req).isSome = true := by
  unfold pullbackDep? at hdep
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at hdep
  | some z =>
    simp only [hw, Option.bind_some] at hdep
    have hthird : ∃ d, z.thirdAt d xs k = true := by
      cases hu : z.departureIndex? .up xs with
      | some v =>
        rw [hu] at hdep; change some v = some k at hdep; cases hdep
        exact ⟨.up, thirdAt_of_departureIndex?_eq_some hu⟩
      | none =>
        rw [hu] at hdep
        exact ⟨.down, thirdAt_of_departureIndex?_eq_some hdep⟩
    obtain ⟨d, ht⟩ := hthird
    obtain ⟨_, hpos, leave, back, hk, hk1, hbd, _, _, stopSeg, hstop, hlu, hld⟩ :=
      thirdShapeAt_props (thirdAt_props ht).2.2
    have hnotext : ¬ z.extendsWith stopSeg := by
      cases d with
      | up => exact not_overlaps_of_leavesUp (hlu rfl)
      | down => exact not_overlaps_of_leavesDown (hld rfl)
    unfold scanHitB? scanHitWith?
    simp only [hw, bind, Option.bind, hstop, decide_eq_false hnotext, Bool.false_eq_true, ↓reduceIte]
    have hstep_some : (scanStep gateB xs z req k).isSome = true := by
      unfold scanStep
      have hflip : back.dir.flip = d := by rw [hbd]; cases d <;> rfl
      simp [hk, hk1, hflip, ht]
    have hk1_lt : k + 1 < xs.length := getElem?_eq_some_lt hk1
    have hk_mem : k ∈ (List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨k - (z.stop - 1), by omega, by omega⟩
    cases hfs : ((List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)).findSome?
        (scanStep gateB xs z req) with
    | some _ => rfl
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hfs k hk_mem
      rw [hnone] at hstep_some; cases hstep_some

/-- **B 项离线充要条件**：离线 `noCapDepOffline?` 与途径二 `pullbackDep?` 分歧，当且仅当离线命中 `.viaExpand` 分支。 -/
theorem offline_dep_ne_iff (xs : List (Seg P)) (seed : Nat) :
    noCapDepOffline? xs seed ≠ pullbackDep? xs seed ↔
      ∃ hit, scanHitB? xs seed false = some hit ∧ hit.branch = .viaExpand := by
  constructor
  · intro hne
    cases hs : scanHitB? xs seed false with
    | none =>
      exfalso
      cases hd : pullbackDep? xs seed with
      | none => exact hne (by simp [noCapDepOffline?, hs, hd])
      | some k =>
        have hsome := scanHitB?_isSome_of_pullbackDep (req := false) hd
        rw [hs] at hsome; cases hsome
    | some hit =>
      cases hb : hit.branch with
      | viaExpand => exact ⟨hit, rfl, hb⟩
      | viaThird =>
        exfalso
        have heq := viaThird_eq_pullbackDep hs hb
        exact hne (by simp [noCapDepOffline?, hs, heq])
  · rintro ⟨hit, hs, hb⟩
    have hne := viaExpand_ne_pullbackDep hs hb
    simp [noCapDepOffline?, hs]
    exact fun h => hne h.symm

private theorem extract_take_eq {α : Type _} (xs : List α) {i j t : Nat} (hjt : j ≤ t) :
    (xs.take t).extract i j = xs.extract i j := by
  simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
  congr 1
  omega

private theorem window?_take_iff {xs : List (Seg P)} {i j t : Nat}
    (hjt : j ≤ t) (ht : t ≤ xs.length) :
    Center.window? (xs.take t) i j = Center.window? xs i j := by
  unfold Center.window?
  have h1 : ¬ j > (xs.take t).length := by rw [List.length_take]; omega
  have h2 : ¬ j > xs.length := by omega
  simp only [h1, h2, ↓reduceIte, extract_take_eq xs hjt]

private theorem take_preserves_maximal_center {xs : List (Seg P)} {seed t : Nat} {z : Center P}
    {stopSeg : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hstop : xs[z.stop]? = some stopSeg) (hnotext : ¬ z.extendsWith stopSeg)
    (ht : z.stop < t) (ht_le : t ≤ xs.length) :
    extRun (xs.take t) seed = extRun xs seed ∧
    Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) = some z := by
  obtain ⟨_, hstop_eq, _, _, _⟩ := window?_start_stop hw
  have hwt : Center.window? (xs.take t) seed z.stop = some z := by
    rw [window?_take_iff (by omega) ht_le, hstop_eq]; exact hw
  have hle_ext : z.stop ≤ seed + extRun (xs.take t) seed := window?_le_extRun hwt
  have hge_ext : seed + extRun (xs.take t) seed ≤ z.stop := by
    by_contra hlt
    obtain ⟨s', hs', hov⟩ := extRun_elem_overlaps hwt (by omega)
    rw [List.getElem?_take_of_lt ht, hstop] at hs'
    cases hs'
    exact hnotext hov
  have hext_eq : extRun (xs.take t) seed = extRun xs seed := by omega
  refine ⟨hext_eq, ?_⟩
  rw [hext_eq, ← hstop_eq]
  exact hwt

private theorem thirdShapeAt_take_eq {z : Center P} {d : Dir} {xs : List (Seg P)} {k t : Nat}
    (hstop : z.stop < t) (hk1 : k + 1 < t) :
    z.thirdShapeAt d (xs.take t) k = z.thirdShapeAt d xs k := by
  unfold Center.thirdShapeAt
  rw [extract_take_eq xs (by omega), List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt hk1]

private theorem thirdAt_take_eq_of_lt {z : Center P} {d : Dir} {xs : List (Seg P)} {k t : Nat}
    (hk : k = z.stop - 1 ∨ k = z.stop) (hkt : k + 1 < t) (hstop_ge : 1 ≤ z.stop) :
    z.thirdAt d (xs.take t) k = z.thirdAt d xs k := by
  unfold Center.thirdAt Center.firstShapeIndex?
  rcases hk with rfl | rfl
  · have h1 := thirdShapeAt_take_eq (z := z) (d := d) (xs := xs) (k := z.stop - 1) (t := t) (by omega) (by omega)
    cases hsh : z.thirdShapeAt d xs (z.stop - 1) with
    | true => simp [List.find?, h1, hsh]
    | false =>
      have hne : z.stop ≠ z.stop - 1 := by omega
      cases hsh2 : z.thirdShapeAt d (xs.take t) z.stop <;>
      cases hsh3 : z.thirdShapeAt d xs z.stop <;>
      simp [List.find?, h1, hsh, hsh2, hsh3, hne]
  · have h1 := thirdShapeAt_take_eq (z := z) (d := d) (xs := xs) (k := z.stop - 1) (t := t) (by omega) (by omega)
    have h2 := thirdShapeAt_take_eq (z := z) (d := d) (xs := xs) (k := z.stop) (t := t) (by omega) (by omega)
    simp [List.find?, h1, h2]

private theorem hasExpansionAfter_false_of_len_lt {xs : List (Seg P)} {z : Center P} {k : Nat}
    (hlen : xs.length < k + 4) :
    hasExpansionAfter xs z k = false := by
  unfold hasExpansionAfter
  have hfs : firstSeedFrom xs (k + 1) = none := by
    unfold firstSeedFrom
    rw [List.find?_eq_none]
    intro n hn
    simp only [List.mem_map, List.mem_range] at hn
    obtain ⟨d, _, rfl⟩ := hn
    unfold Center.window?
    have : k + 1 + d + 3 > xs.length := by omega
    simp [this]
  rw [hfs]

private theorem scanHitB?_take_isSome_at_k_add_2 {xs : List (Seg P)} {seed t : Nat} {req : Bool}
    {hit : ScanHit P}
    (h : scanHitB? (xs.take t) seed req = some hit) (hb : hit.branch = .viaThird) :
    hit.k + 2 ≤ t ∧ (scanHitB? (xs.take (hit.k + 2)) seed req).isSome = true := by
  obtain ⟨hw, ⟨next, hnx, hnotext⟩, _, _, hstep, _⟩ := scanHitWith?_extract h
  obtain ⟨leave, back, hk, hk1, _, _, hside, hcases⟩ := scanStep_cases hstep
  rcases hcases with ⟨_, ht, _⟩ | ⟨hcontra, _⟩
  · have hk1_lt : hit.k + 1 < (xs.take t).length := getElem?_eq_some_lt hk1
    have ht_ge : hit.k + 2 ≤ t := by rw [List.length_take] at hk1_lt; omega
    have hk2_le_xs : hit.k + 2 ≤ xs.length := by rw [List.length_take] at hk1_lt; omega
    refine ⟨ht_ge, ?_⟩
    obtain ⟨_, hpos, _⟩ := thirdShapeAt_props (thirdAt_props ht).2.2
    have hstop_ge : 1 ≤ hit.z.stop := by unfold Center.stop Center.cover; simp; omega
    have hstop_lt_k2 : hit.z.stop < hit.k + 2 := by omega
    have htake_take : (xs.take t).take (hit.k + 2) = xs.take (hit.k + 2) := by
      rw [List.take_take, Nat.min_eq_left ht_ge]
    have hlen_t_ge : hit.k + 2 ≤ (xs.take t).length := by omega
    have ⟨_, hwt⟩ := take_preserves_maximal_center hw hnx hnotext hstop_lt_k2 hlen_t_ge
    rw [htake_take] at hwt
    have hstop_k2 : (xs.take (hit.k + 2))[hit.z.stop]? = some next := by
      rw [← htake_take, List.getElem?_take_of_lt hstop_lt_k2, hnx]
    have hk_k2 : (xs.take (hit.k + 2))[hit.k]? = some leave := by
      rw [← htake_take, List.getElem?_take_of_lt (by omega), hk]
    have hk1_k2 : (xs.take (hit.k + 2))[hit.k + 1]? = some back := by
      rw [← htake_take, List.getElem?_take_of_lt (by omega), hk1]
    have hpos' : hit.k = hit.z.stop - 1 ∨ hit.k = hit.z.stop := by omega
    have ht_k2 : hit.z.thirdAt hit.side (xs.take (hit.k + 2)) hit.k = true := by
      rw [← htake_take, thirdAt_take_eq_of_lt hpos' (by omega) hstop_ge]
      exact ht
    unfold scanHitB? scanHitWith?
    simp only [hwt, bind, Option.bind, hstop_k2, decide_eq_false hnotext, Bool.false_eq_true, ↓reduceIte]
    have hlen_k2 : (xs.take (hit.k + 2)).length = hit.k + 2 := by
      rw [List.length_take]; omega
    have hk_mem : hit.k ∈ (List.range ((xs.take (hit.k + 2)).length - (hit.z.stop - 1))).map ((hit.z.stop - 1) + ·) := by
      simp only [hlen_k2, List.mem_map, List.mem_range]
      exact ⟨hit.k - (hit.z.stop - 1), by omega, by omega⟩
    have hstep_some : (scanStep gateB (xs.take (hit.k + 2)) hit.z req hit.k).isSome = true := by
      unfold scanStep
      simp [hk_k2, hk1_k2, hside.symm, ht_k2]
    cases hfs : ((List.range ((xs.take (hit.k + 2)).length - (hit.z.stop - 1))).map ((hit.z.stop - 1) + ·)).findSome?
        (scanStep gateB (xs.take (hit.k + 2)) hit.z req) with
    | some _ => rfl
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hfs hit.k hk_mem
      rw [hnone] at hstep_some; cases hstep_some
  · rw [hb] at hcontra; cases hcontra

/-- **A 项核心不可达定理（在线 `.viaThird` 标志位恒假）**：
    在 `onlineScanHitB?`（即 `firstOnlineBreakOrExpand?`）中，凡经 `.viaThird` 命中，
    必在 `t = hit.k + 2` 处即刻停止，且返回的 `hit.hasExp` 恒为 `false`。
    从而在在线扫描器里，第三类分支的布尔标志在任何 `List (Seg P)` 上都不可触发行为 1 或行为 3。 -/
theorem online_viaThird_hasExp_false {xs : List (Seg P)} {seed t : Nat} {req : Bool}
    {hit : ScanHit P}
    (h : onlineScanHitB? xs seed req = some (t, hit)) (hb : hit.branch = .viaThird) :
    t = hit.k + 2 ∧ hit.hasExp = false := by
  unfold onlineScanHitB? onlineScanHitWith? at h
  obtain ⟨l₁, t', l₂, hsplit, hmap, hnone⟩ := findSome?_eq_some_minimal _ _ h
  cases hs : scanHitWith? gateB (xs.take t') seed req with
  | none => simp [hs] at hmap
  | some h' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hsB : scanHitB? (xs.take t') seed req = some h' := hs
    obtain ⟨_, hlt_in⟩ := range_split_lt hsplit
    obtain ⟨ht_ge, hsome_k2⟩ := scanHitB?_take_isSome_at_k_add_2 hsB hb
    have ht_eq_k2 : t' = h'.k + 2 := by
      by_contra hne
      have hlt : h'.k + 2 < t' := by omega
      have hn := hnone (h'.k + 2) (hlt_in (h'.k + 2) hlt)
      cases hc : scanHitB? (xs.take (h'.k + 2)) seed req with
      | none => rw [hc] at hsome_k2; cases hsome_k2
      | some _ => unfold scanHitB? at hc; simp [hc] at hn
    refine ⟨ht_eq_k2, ?_⟩
    obtain ⟨_, _, _, _, hstep, _⟩ := scanHitWith?_extract hsB
    obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
    rcases hcases with ⟨_, _, hhexp⟩ | ⟨hcontra, _⟩
    · rw [hhexp]
      apply hasExpansionAfter_false_of_len_lt
      rw [List.length_take]; omega
    · rw [hb] at hcontra; cases hcontra

private theorem findSome?_range_eq_some {α : Type _} (n m : Nat) (f : Nat → Option α) (v : α)
    (hmn : m < n) (hlt : ∀ t' < m, f t' = none) (hfm : f m = some v) :
    (List.range n).findSome? f = some v := by
  have hsub : ∃ r, List.range n = List.range m ++ m :: r := by
    have : n = m + (n - m) := by omega
    rw [this, List.range_add]
    cases hd : n - m with
    | zero => omega
    | succ d =>
      refine ⟨(List.range d).map (fun x => m + (x + 1)), ?_⟩
      rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
      rfl
  obtain ⟨r, hr⟩ := hsub
  rw [hr, List.findSome?_append]
  have hpref_none : (List.range m).findSome? f = none := by
    rw [List.findSome?_eq_none_iff]
    intro x hx; exact hlt x (List.mem_range.mp hx)
  rw [hpref_none]
  simp [List.findSome?, hfm]

/-- **B 项核心定理（在线单向包含）**：
    对任意 `xs : List (Seg P)`，只要途径二 `pullbackDep? xs seed = some k`，
    在线扫描器 `onlineScanHitB? xs seed false` 必在 `t = k + 2` 处经 `.viaThird` 命中同一个 `k`（且 `hasExp = false`）。 -/
theorem online_agrees_whenever_dep_some {xs : List (Seg P)} {seed k : Nat}
    (hdep : pullbackDep? xs seed = some k) :
    ∃ hit, onlineScanHitB? xs seed false = some (k + 2, hit) ∧
      hit.branch = .viaThird ∧ hit.k = k ∧ hit.hasExp = false := by
  unfold pullbackDep? at hdep
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at hdep
  | some z =>
    simp only [hw, Option.bind_some] at hdep
    have hthird : ∃ d, z.thirdAt d xs k = true := by
      cases hu : z.departureIndex? .up xs with
      | some v =>
        rw [hu] at hdep; change some v = some k at hdep; cases hdep
        exact ⟨.up, thirdAt_of_departureIndex?_eq_some hu⟩
      | none =>
        rw [hu] at hdep
        exact ⟨.down, thirdAt_of_departureIndex?_eq_some hdep⟩
    obtain ⟨d, ht⟩ := hthird
    obtain ⟨_, hpos, leave, back, hk, hk1, hbd, _, _, stopSeg, hstop, hlu, hld⟩ :=
      thirdShapeAt_props (thirdAt_props ht).2.2
    have hnotext : ¬ z.extendsWith stopSeg := by
      cases d with
      | up => exact not_overlaps_of_leavesUp (hlu rfl)
      | down => exact not_overlaps_of_leavesDown (hld rfl)
    have hstop_ge : 1 ≤ z.stop := by unfold Center.stop Center.cover; simp; omega
    have hk1_lt : k + 1 < xs.length := getElem?_eq_some_lt hk1
    have hnone_before : ∀ t' < k + 2, scanHitB? (xs.take t') seed false = none := by
      intro t' ht'
      cases hs : scanHitB? (xs.take t') seed false with
      | none => rfl
      | some h' =>
        exfalso
        obtain ⟨hw', ⟨nxt', hnx', hnotext'⟩, _, _, hstep', _⟩ := scanHitWith?_extract hs
        have hstop_lt_t' : h'.z.stop < t' := by
          have := getElem?_eq_some_lt hnx'
          rw [List.length_take] at this; omega
        have hstop'_eq := (window?_start_stop hw').2.1
        have hz_eq : h'.z = z := by
          have hwt_xs : Center.window? xs seed h'.z.stop = some h'.z := by
            rw [← window?_take_iff (t := t') (by omega) (by omega), hstop'_eq]
            exact hw'
          have hle_z := window?_le_extRun hwt_xs
          have heq_stop : h'.z.stop = seed + extRun xs seed := by
            by_contra hne
            obtain ⟨s', hs', hov⟩ := extRun_elem_overlaps hwt_xs (by omega)
            rw [List.getElem?_take_of_lt hstop_lt_t', hs'] at hnx'
            cases hnx'
            exact hnotext' hov
          rw [heq_stop] at hwt_xs
          rw [hw] at hwt_xs
          exact (Option.some.inj hwt_xs).symm
        subst hz_eq
        have hk_stop : k = h'.z.stop ∧ t' = h'.z.stop + 1 := by omega
        obtain ⟨_, ht'_val⟩ := hk_stop
        obtain ⟨_, _, _, hk1', _, _, _, hcases'⟩ := scanStep_cases hstep'
        have hk'1_lt : h'.k + 1 < (xs.take t').length := getElem?_eq_some_lt hk1'
        have hk'_ge : h'.z.stop - 1 ≤ h'.k := (scanHitWith?_extract hs).2.2.1
        have hk'_eq : h'.k = h'.z.stop - 1 := by rw [List.length_take] at hk'1_lt; omega
        rcases hcases' with ⟨_, ht_t', _⟩ | ⟨_, _, _, _, hexp', _⟩
        · rw [hk'_eq] at ht_t'
          rw [thirdAt_take_eq_of_lt (Or.inl rfl) (by omega) hstop_ge] at ht_t'
          cases hd' : h'.side <;> cases dd : d
          · rw [hd'] at ht_t'; rw [dd] at ht
            have hfs1 := (thirdAt_props ht).2.1
            have hfs2 := (thirdAt_props ht_t').2.1
            rw [hfs1] at hfs2
            have : k = h'.z.stop - 1 := Option.some.inj hfs2
            omega
          · rw [hd'] at ht_t'; rw [dd] at ht; exact thirdAt_dir_exclusive ht_t' ht
          · rw [hd'] at ht_t'; rw [dd] at ht; exact thirdAt_dir_exclusive ht ht_t'
          · rw [hd'] at ht_t'; rw [dd] at ht
            have hfs1 := (thirdAt_props ht).2.1
            have hfs2 := (thirdAt_props ht_t').2.1
            rw [hfs1] at hfs2
            have : k = h'.z.stop - 1 := Option.some.inj hfs2
            omega
        · have hf : hasExpansionAfter (xs.take t') h'.z h'.k = false := by
            apply hasExpansionAfter_false_of_len_lt
            rw [List.length_take]; omega
          rw [hf] at hexp'; cases hexp'
    have hstop_lt_k2 : z.stop < k + 2 := by omega
    have ⟨_, hwt⟩ := take_preserves_maximal_center hw hstop hnotext hstop_lt_k2 (by omega)
    have hstop_k2 : (xs.take (k + 2))[z.stop]? = some stopSeg := by
      rw [List.getElem?_take_of_lt hstop_lt_k2, hstop]
    have hpos' : k = z.stop - 1 ∨ k = z.stop := by omega
    have ht_k2 : z.thirdAt d (xs.take (k + 2)) k = true := by
      rw [thirdAt_take_eq_of_lt hpos' (by omega) hstop_ge]; exact ht
    have hlen_k2 : (xs.take (k + 2)).length = k + 2 := by
      rw [List.length_take]; omega
    have hstep_prev_none : k = z.stop → scanStep gateB (xs.take (k + 2)) z false (z.stop - 1) = none := by
      intro hkz
      cases hsp : scanStep gateB (xs.take (k + 2)) z false (z.stop - 1) with
      | none => rfl
      | some h' =>
        exfalso
        obtain ⟨_, _, _, _, _, _, _, hcases'⟩ := scanStep_cases hsp
        rcases hcases' with ⟨_, ht', _⟩ | ⟨_, _, _, _, hexp', _⟩
        · rw [thirdAt_take_eq_of_lt (Or.inl rfl) (by omega) hstop_ge] at ht'
          cases hd' : h'.side <;> cases dd : d
          · rw [hd'] at ht'; rw [dd] at ht
            have hfs1 := (thirdAt_props ht).2.1
            have hfs2 := (thirdAt_props ht').2.1
            rw [hfs1] at hfs2
            have : k = z.stop - 1 := Option.some.inj hfs2
            omega
          · rw [hd'] at ht'; rw [dd] at ht; exact thirdAt_dir_exclusive ht' ht
          · rw [hd'] at ht'; rw [dd] at ht; exact thirdAt_dir_exclusive ht ht'
          · rw [hd'] at ht'; rw [dd] at ht
            have hfs1 := (thirdAt_props ht).2.1
            have hfs2 := (thirdAt_props ht').2.1
            rw [hfs1] at hfs2
            have : k = z.stop - 1 := Option.some.inj hfs2
            omega
        · have hf : hasExpansionAfter (xs.take (k + 2)) z (z.stop - 1) = false := by
            apply hasExpansionAfter_false_of_len_lt
            rw [hlen_k2]; omega
          rw [hf] at hexp'; cases hexp'
    have hstep_k : ∃ hit, scanStep gateB (xs.take (k + 2)) z false k = some hit ∧
        hit.branch = .viaThird ∧ hit.k = k ∧ hit.hasExp = false := by
      unfold scanStep
      rw [List.getElem?_take_of_lt (by omega), hk, List.getElem?_take_of_lt (by omega), hk1]
      have hflip : back.dir.flip = d := by rw [hbd]; cases d <;> rfl
      have hhexp : hasExpansionAfter (xs.take (k + 2)) z k = false := by
        apply hasExpansionAfter_false_of_len_lt; rw [hlen_k2]; omega
      simp [hflip, ht_k2, hhexp]
    obtain ⟨hit, hstep_k, hbr, hk_hit, hhexp_hit⟩ := hstep_k
    have hscan_k2 : scanHitB? (xs.take (k + 2)) seed false = some hit := by
      unfold scanHitB? scanHitWith?
      simp only [hwt, bind, Option.bind, hstop_k2, decide_eq_false hnotext, Bool.false_eq_true,
        ↓reduceIte, hlen_k2]
      rcases hpos' with hkm | hkz
      · have hsub : k + 2 - (z.stop - 1) = 2 := by omega
        have hlist : (List.range (k + 2 - (z.stop - 1))).map ((z.stop - 1) + ·) =
            [z.stop - 1, z.stop - 1 + 1] := by
          rw [hsub]; rfl
        rw [hlist, ← hkm]
        simp [List.findSome?, hstep_k]
      · have hsub : k + 2 - (z.stop - 1) = 3 := by omega
        have hlist : (List.range (k + 2 - (z.stop - 1))).map ((z.stop - 1) + ·) =
            [z.stop - 1, z.stop, z.stop + 1] := by
          rw [hsub]
          have h3 : List.range 3 = [0, 1, 2] := rfl
          rw [h3]
          simp only [List.map_cons, List.map_nil, Nat.add_zero]
          have h1 : z.stop - 1 + 1 = z.stop := by omega
          have h2 : z.stop - 1 + 2 = z.stop + 1 := by omega
          rw [h1, h2]
        rw [hlist, List.findSome?_cons, hstep_prev_none hkz, List.findSome?_cons, ← hkz, hstep_k]
    refine ⟨hit, ?_, hbr, hk_hit, hhexp_hit⟩
    unfold onlineScanHitB? onlineScanHitWith?
    apply findSome?_range_eq_some (xs.length + 1) (k + 2) _ (k + 2, hit) (by omega)
    · intro t' ht'
      have := hnone_before t' ht'
      unfold scanHitB? at this
      simp [this]
    · unfold scanHitB? at hscan_k2
      simp [hscan_k2]

/-- 若在线扫描器返回 `.viaThird`，则完整序列上的 `pullbackDep?` 必等于 `some hit.k`。 -/
theorem pullbackDep_of_online_viaThird {xs : List (Seg P)} {seed t : Nat} {req : Bool}
    {hit : ScanHit P}
    (h : onlineScanHitB? xs seed req = some (t, hit)) (hb : hit.branch = .viaThird) :
    pullbackDep? xs seed = some hit.k := by
  have ⟨ht_k2, _⟩ := online_viaThird_hasExp_false h hb
  unfold onlineScanHitB? onlineScanHitWith? at h
  obtain ⟨_, t', _, hsplit, hmap, _⟩ := findSome?_eq_some_minimal _ _ h
  cases hs : scanHitWith? gateB (xs.take t') seed req with
  | none => simp [hs] at hmap
  | some h' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    have hsB : scanHitB? (xs.take t') seed req = some h' := hs
    obtain ⟨ht_le, _⟩ := range_split_lt hsplit
    obtain ⟨hw, ⟨next, hnx, hnotext⟩, _, _, hstep, _⟩ := scanHitWith?_extract hsB
    obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
    rcases hcases with ⟨_, ht_pref, _⟩ | ⟨hcontra, _⟩
    · have hstop_lt_t : h'.z.stop < t' := by
        have := getElem?_eq_some_lt hnx
        rw [List.length_take] at this; omega
      have hstop_xs : xs[h'.z.stop]? = some next := by
        rw [List.getElem?_take_of_lt hstop_lt_t] at hnx; exact hnx
      have hst_eq := (window?_start_stop hw).2.1
      have hw_xs : Center.window? xs seed (seed + extRun xs seed) = some h'.z := by
        have hw_at_stop : Center.window? xs seed h'.z.stop = some h'.z := by
          rw [← window?_take_iff (t := t') (by omega) (by omega), hst_eq]; exact hw
        have hle := window?_le_extRun hw_at_stop
        have heq : h'.z.stop = seed + extRun xs seed := by
          by_contra hne
          obtain ⟨s', hs', hov⟩ := extRun_elem_overlaps hw_at_stop (by omega)
          rw [hstop_xs] at hs'; cases hs'
          exact hnotext hov
        rw [heq] at hw_at_stop; exact hw_at_stop
      obtain ⟨_, hpos, _⟩ := thirdShapeAt_props (thirdAt_props ht_pref).2.2
      have hstop_ge : 1 ≤ h'.z.stop := by unfold Center.stop Center.cover; simp; omega
      have hpos' : h'.k = h'.z.stop - 1 ∨ h'.k = h'.z.stop := by omega
      have ht_xs : h'.z.thirdAt h'.side xs h'.k = true := by
        rw [← thirdAt_take_eq_of_lt (t := t') hpos' (by omega) hstop_ge]; exact ht_pref
      unfold pullbackDep?
      rw [hw_xs]
      simp only [Option.bind_some]
      cases hs_dir : h'.side with
      | up =>
        rw [hs_dir] at ht_xs
        rw [departureIndex?_eq_some_of_thirdAt ht_xs]; rfl
      | down =>
        rw [hs_dir] at ht_xs
        have hup_none : h'.z.departureIndex? .up xs = none := by
          cases hu : h'.z.departureIndex? .up xs with
          | none => rfl
          | some k' => exact False.elim (thirdAt_dir_exclusive (thirdAt_of_departureIndex?_eq_some hu) ht_xs)
        rw [hup_none, departureIndex?_eq_some_of_thirdAt ht_xs]; rfl
    · rw [hb] at hcontra; cases hcontra

/-- **B 项在线充要条件（分支版）**：
    在线 `noCapDepOnline?` 与途径二 `pullbackDep?` 分歧，当且仅当在线扫描器命中 `.viaExpand` 分支。 -/
theorem online_dep_ne_iff_viaExpand (xs : List (Seg P)) (seed : Nat) :
    noCapDepOnline? xs seed ≠ pullbackDep? xs seed ↔
      ∃ t hit, onlineScanHitB? xs seed false = some (t, hit) ∧ hit.branch = .viaExpand := by
  constructor
  · intro hne
    cases hon : onlineScanHitB? xs seed false with
    | none =>
      exfalso
      cases hd : pullbackDep? xs seed with
      | none => exact hne (by simp [noCapDepOnline?, hon, hd])
      | some k =>
        obtain ⟨hit, hon', _⟩ := online_agrees_whenever_dep_some hd
        rw [hon] at hon'; cases hon'
    | some p =>
      obtain ⟨t, hit⟩ := p
      cases hb : hit.branch with
      | viaExpand => exact ⟨t, hit, rfl, hb⟩
      | viaThird =>
        exfalso
        have hd := pullbackDep_of_online_viaThird hon hb
        exact hne (by simp [noCapDepOnline?, hon, hd])
  · rintro ⟨t, hit, hon, hb⟩
    intro heq
    have hdep_some : pullbackDep? xs seed = some hit.k := by
      rw [← heq]; simp [noCapDepOnline?, hon]
    obtain ⟨hit', hon', hb', _, _⟩ := online_agrees_whenever_dep_some hdep_some
    rw [hon] at hon'
    have hhit : hit = hit' := (Prod.mk.inj (Option.some.inj hon')).2
    rw [hhit, hb'] at hb; cases hb

/-- **B 项在线充要条件（单向补全版）**：
    在线 `noCapDepOnline?` 与途径二 `pullbackDep?` 分歧，当且仅当 `pullbackDep? = none` 且在线扫描器有值。 -/
theorem online_dep_ne_iff (xs : List (Seg P)) (seed : Nat) :
    noCapDepOnline? xs seed ≠ pullbackDep? xs seed ↔
      pullbackDep? xs seed = none ∧ (noCapDepOnline? xs seed).isSome = true := by
  constructor
  · intro hne
    obtain ⟨t, hit, hon, hb⟩ := (online_dep_ne_iff_viaExpand xs seed).mp hne
    refine ⟨?_, by simp [noCapDepOnline?, hon]⟩
    cases hd : pullbackDep? xs seed with
    | none => rfl
    | some k =>
      obtain ⟨hit', hon', hb', _, _⟩ := online_agrees_whenever_dep_some hd
      rw [hon] at hon'
      have hhit : hit = hit' := (Prod.mk.inj (Option.some.inj hon')).2
      rw [hhit, hb'] at hb; cases hb
  · rintro ⟨hnone, hsome⟩
    intro heq
    rw [heq, hnone] at hsome
    cases hsome

/-- **B 项交替共端底层恒同定理（离线）**：在交替共端段列上，离线 `noCapDepOffline?` 与途径二 `pullbackDep?` 恒同。 -/
theorem dep_eq_on_zigzag_offline {xs : List (Seg P)} {seed : Nat}
    (halt : Alternating xs) (hjoin : Joined xs) :
    noCapDepOffline? xs seed = pullbackDep? xs seed := by
  by_contra hne
  obtain ⟨hit, hs, hb⟩ := (offline_dep_ne_iff xs seed).mp hne
  exact expandB_unreachable_on_zigzag halt hjoin hs hb

private theorem alternating_take {xs : List (Seg P)} (halt : Alternating xs) (t : Nat) :
    Alternating (xs.take t) := by
  intro n a b ha hb
  have h1 : n + 1 < t := by
    have := getElem?_eq_some_lt hb; rw [List.length_take] at this; omega
  rw [List.getElem?_take_of_lt (by omega)] at ha
  rw [List.getElem?_take_of_lt h1] at hb
  exact halt ha hb

private theorem joined_take {xs : List (Seg P)} (hjoin : Joined xs) (t : Nat) :
    Joined (xs.take t) := by
  intro n a b ha hb
  have h1 : n + 1 < t := by
    have := getElem?_eq_some_lt hb; rw [List.length_take] at this; omega
  rw [List.getElem?_take_of_lt (by omega)] at ha
  rw [List.getElem?_take_of_lt h1] at hb
  exact hjoin ha hb

/-- **B 项交替共端底层恒同定理（在线）**：在交替共端段列上，在线 `noCapDepOnline?` 与途径二 `pullbackDep?` 恒同。 -/
theorem dep_eq_on_zigzag_online {xs : List (Seg P)} {seed : Nat}
    (halt : Alternating xs) (hjoin : Joined xs) :
    noCapDepOnline? xs seed = pullbackDep? xs seed := by
  by_contra hne
  obtain ⟨t, hit, hon, hb⟩ := (online_dep_ne_iff_viaExpand xs seed).mp hne
  unfold onlineScanHitB? onlineScanHitWith? at hon
  obtain ⟨_, t', _, _, hmap, _⟩ := findSome?_eq_some_minimal _ _ hon
  cases hs : scanHitWith? gateB (xs.take t') seed false with
  | none => simp [hs] at hmap
  | some h' =>
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    obtain ⟨rfl, rfl⟩ := hmap
    exact expandB_unreachable_on_zigzag (alternating_take halt t') (joined_take hjoin t') hs hb

/-- `.viaExpand` 命中要求段列长度至少为 7。 -/
theorem viaExpand_min_length_seven {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (h : scanHitB? xs seed false = some hit) (hb : hit.branch = .viaExpand) :
    7 ≤ xs.length := by
  obtain ⟨_, _, _, _, hstep, _⟩ := scanHitWith?_extract h
  obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
  rcases hcases with ⟨hcontra, _⟩ | ⟨_, _, _, hgate, hexp, _⟩
  · rw [hb] at hcontra; cases hcontra
  · unfold gateB at hgate
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    have hk_ge : 3 ≤ hit.k := by omega
    by_contra hlt
    have hf := hasExpansionAfter_false_of_len_lt (xs := xs) (z := hit.z) (k := hit.k) (by omega)
    rw [hf] at hexp; cases hexp

end OnlineAndDeparture

section SameLevel0AndZigzagInvariants

variable {P : Type _} [LinearOrder P]

/-- 缝单调不变量：存在缝价位列 `p : Nat → P` 使得相邻块共享 `p (i+1) ∈ xs[i].range ∩ xs[i+1].range`，
    且向上块 `p i ≤ p (i+1)`，向下块 `p (i+1) ≤ p i`。 -/
def SeamMonotone (xs : List (Seg P)) : Prop :=
  xs = [] ∨ ∃ p : Nat → P, ∀ ⦃i s⦄, xs[i]? = some s →
    s.range.lo ≤ p i ∧ p i ≤ s.range.hi ∧
    s.range.lo ≤ p (i + 1) ∧ p (i + 1) ≤ s.range.hi ∧
    (match s.dir with | .up => p i ≤ p (i + 1) | .down => p (i + 1) ≤ p i)

/-- 任意共端段列（`Joined`）自身满足 `SeamMonotone`。 -/
theorem seamMonotone_of_joined {xs : List (Seg P)} (hjoin : Joined xs) : SeamMonotone xs := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons a rest =>
    right
    let p : Nat → P := fun i =>
      match i with
      | 0 => a.zigStart
      | k + 1 =>
        match (a :: rest)[k]? with
        | some s => s.zigEnd
        | none => a.zigStart
    refine ⟨p, ?_⟩
    intro i s hi
    have hlo_start : s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
      cases hd : s.dir <;> simp [Seg.zigStart, hd, s.range.ordered]
    have hlo_end : s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
      cases hd : s.dir <;> simp [Seg.zigEnd, hd, s.range.ordered]
    have hpi : p i = s.zigStart := by
      cases i with
      | zero =>
        simp only [p]
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        rw [hi]
      | succ k =>
        have hk1_lt : k + 1 < (a :: rest).length := getElem?_eq_some_lt hi
        cases hprev : (a :: rest)[k]? with
        | none =>
          have := List.getElem?_eq_none_iff.mp hprev
          omega
        | some prev =>
          simp only [p, hprev]
          exact hjoin hprev hi
    have hpi1 : p (i + 1) = s.zigEnd := by
      simp [p, hi]
    rw [hpi, hpi1]
    refine ⟨hlo_start.1, hlo_start.2, hlo_end.1, hlo_end.2, ?_⟩
    cases hd : s.dir <;> simp [Seg.zigStart, Seg.zigEnd, hd, s.range.ordered]

private theorem hull_three_contains (a b c : Seg P) :
    let h := hullInterval a.range [b.range, c.range]
    h.lo ≤ a.range.lo ∧ a.range.hi ≤ h.hi ∧
    h.lo ≤ b.range.lo ∧ b.range.hi ≤ h.hi ∧
    h.lo ≤ c.range.lo ∧ c.range.hi ≤ h.hi := by
  simp only [hullInterval, List.foldl]
  refine ⟨le_trans (min_le_left _ _) (min_le_left _ _),
          le_trans (le_max_left _ _) (le_max_left _ _),
          le_trans (min_le_left _ _) (min_le_right _ _),
          le_trans (le_max_right _ _) (le_max_left _ _),
          min_le_right _ _, le_max_right _ _⟩

private theorem extract_three {α : Type _} (xs : List α) {i : Nat} (h : i + 2 < xs.length) :
    xs.extract i (i + 3) = [xs[i], xs[i + 1], xs[i + 2]] := by
  have heq : xs.extract i (i + 3) = (xs.drop i).take 3 := by
    rw [List.extract_eq_take_drop]
    congr 1; omega
  rw [heq]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro idx h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    match idx with | 0 => rfl | 1 => rfl | 2 => rfl

/-- 同级别第 0 层（每三段成核粗化为一段）在交替共端底层上保持 `Alternating` 与 `SeamMonotone`。 -/
theorem sl0_coarsen_alt_and_seamMonotone {base ys : List (Seg P)}
    (halt : Alternating base) (hjoin : Joined base)
    (hlen : ys.length * 3 ≤ base.length)
    (hblk : ∀ i, i < ys.length →
      Center.CanSeedCenter base (3 * i) = true ∧
      BlockRule.coarsen base (3 * i) (3 * i + 3) .firstSegment = ys[i]?) :
    Alternating ys ∧ SeamMonotone ys := by
  have getBlock : ∀ i (hi : i < ys.length),
      ∃ a b c, base[3 * i]? = some a ∧ base[3 * i + 1]? = some b ∧ base[3 * i + 2]? = some c ∧
        (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2 ∧
        ys[i]? = some ⟨a.dir, hullInterval a.range [b.range, c.range],
          (a.source.join b.source).join c.source⟩ := by
    intro i hi
    obtain ⟨hseed, hcoar⟩ := hblk i hi
    have hlt2 : 3 * i + 2 < base.length := by omega
    have ha : base[3 * i]? = some base[3 * i] := List.getElem?_eq_getElem (by omega)
    have hb : base[3 * i + 1]? = some base[3 * i + 1] := List.getElem?_eq_getElem (by omega)
    have hc : base[3 * i + 2]? = some base[3 * i + 2] := List.getElem?_eq_getElem hlt2
    unfold Center.CanSeedCenter at hseed
    rw [ha, hb, hc] at hseed
    have hsb : (Center.seedBounds base[3 * i] base[3 * i + 1] base[3 * i + 2]).1 ≤
        (Center.seedBounds base[3 * i] base[3 * i + 1] base[3 * i + 2]).2 :=
      of_decide_eq_true hseed
    have hex := extract_three base hlt2
    unfold BlockRule.coarsen at hcoar
    have hcond : 3 * i < 3 * i + 3 ∧ 3 * i + 3 ≤ base.length := by omega
    simp only [hcond, and_self, ↓reduceIte, hex, CoarseDirPolicy.dirOf, List.map, List.foldl] at hcoar
    exact ⟨base[3 * i], base[3 * i + 1], base[3 * i + 2], ha, hb, hc, hsb, hcoar.symm⟩
  have halt_ys : Alternating ys := by
    intro n x y hx hy
    have hn1 : n + 1 < ys.length := getElem?_eq_some_lt hy
    obtain ⟨a1, b1, c1, ha1, hb1, hc1, _, hx'⟩ := getBlock n (by omega)
    obtain ⟨a2, b2, c2, ha2, _, _, _, hy'⟩ := getBlock (n + 1) hn1
    rw [hx] at hx'; cases hx'
    rw [hy] at hy'; cases hy'
    have h12 : a1.dir ≠ b1.dir := halt ha1 hb1
    have h23 : b1.dir ≠ c1.dir := halt hb1 hc1
    have h34 : c1.dir ≠ a2.dir := halt hc1 (by simpa [Nat.mul_add] using ha2)
    cases hda : a1.dir <;> cases hdb : b1.dir <;> cases hdc : c1.dir <;> cases hda2 : a2.dir <;>
      simp_all
  have hseam_ys : SeamMonotone ys := by
    by_cases hnil : ys = []
    · exact Or.inl hnil
    · right
      have h0 : 0 < ys.length := List.length_pos_iff.mpr hnil
      obtain ⟨a0, _, _, _, _, _, _, _⟩ := getBlock 0 h0
      let p : Nat → P := fun i =>
        match base[3 * i]? with
        | some s => s.zigStart
        | none =>
          match i with
          | 0 => a0.zigStart
          | k + 1 =>
            match base[3 * k + 2]? with
            | some s => s.zigEnd
            | none => a0.zigStart
      refine ⟨p, ?_⟩
      intro i s hs
      have hi : i < ys.length := getElem?_eq_some_lt hs
      obtain ⟨a, b, c, ha, hb, hc, hsb, hs'⟩ := getBlock i hi
      rw [hs] at hs'; cases hs'
      have hpi : p i = a.zigStart := by simp [p, ha]
      have hpi1 : p (i + 1) = c.zigEnd := by
        simp only [p]
        cases hnext : base[3 * (i + 1)]? with
        | some nxt =>
          have : 3 * (i + 1) = (3 * i + 2) + 1 := by omega
          rw [this] at hnext
          exact (hjoin hc hnext).symm
        | none => simp [hc]
      rw [hpi, hpi1]
      have hhull := hull_three_contains a b c
      have ha_lo : a.range.lo ≤ a.zigStart ∧ a.zigStart ≤ a.range.hi := by
        cases hd : a.dir <;> simp [Seg.zigStart, hd, a.range.ordered]
      have hc_lo : c.range.lo ≤ c.zigEnd ∧ c.zigEnd ≤ c.range.hi := by
        cases hd : c.dir <;> simp [Seg.zigEnd, hd, c.range.ordered]
      refine ⟨le_trans hhull.1 ha_lo.1, le_trans ha_lo.2 hhull.2.1,
              le_trans hhull.2.2.2.2.1 hc_lo.1, le_trans hc_lo.2 hhull.2.2.2.2.2, ?_⟩
      have h12 : a.dir ≠ b.dir := halt ha hb
      have h23 : b.dir ≠ c.dir := halt hb hc
      unfold Center.seedBounds at hsb
      simp only at hsb
      cases hda : a.dir with
      | up =>
        have hdb : b.dir = .down := by cases hb' : b.dir <;> simp_all
        have hdc : c.dir = .up := by cases hc' : c.dir <;> simp_all
        simp only [Seg.zigStart, Seg.zigEnd, hda, hdc]
        exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_trans hsb (min_le_right _ _))
      | down =>
        have hdb : b.dir = .up := by cases hb' : b.dir <;> simp_all
        have hdc : c.dir = .down := by cases hc' : c.dir <;> simp_all
        simp only [Seg.zigStart, Seg.zigEnd, hda, hdc]
        exact le_trans (le_max_right _ _)
          (le_trans hsb (le_trans (min_le_left _ _) (min_le_left _ _)))
  exact ⟨halt_ys, hseam_ys⟩

private theorem canSeedCenter_of_mem_three {ys : List (Seg P)} {j : Nat} {a b c : Seg P} {x : P}
    (ha : ys[j]? = some a) (hb : ys[j + 1]? = some b) (hc : ys[j + 2]? = some c)
    (h1 : a.range.lo ≤ x ∧ x ≤ a.range.hi)
    (h2 : b.range.lo ≤ x ∧ x ≤ b.range.hi)
    (h3 : c.range.lo ≤ x ∧ x ≤ c.range.hi) :
    Center.CanSeedCenter ys j = true := by
  unfold Center.CanSeedCenter Center.seedBounds
  rw [ha, hb, hc]
  simp only [decide_eq_true_eq]
  exact le_trans (max_le (max_le h1.1 h2.1) h3.1) (le_min (le_min h1.2 h2.2) h3.2)

/-- **核心组合引理（`Alternating ∧ SeamMonotone` 上不存在相邻两处均不成核）**：
    只要段列满足方向交替与缝单调，不可能出现 `CanSeedCenter ys j = false` 与 `CanSeedCenter ys (j + 1) = false` 同时成立。 -/
theorem no_two_consecutive_nonseed_of_alt_seam {ys : List (Seg P)} {j : Nat}
    (halt : Alternating ys) (hseam : SeamMonotone ys) (hlen : j + 3 < ys.length)
    (h0 : Center.CanSeedCenter ys j = false) (h1 : Center.CanSeedCenter ys (j + 1) = false) :
    False := by
  rcases hseam with rfl | ⟨p, hp⟩
  · simp at hlen
  have ha : ys[j]? = some ys[j] := List.getElem?_eq_getElem (by omega)
  have hb : ys[j + 1]? = some ys[j + 1] := List.getElem?_eq_getElem (by omega)
  have hc : ys[j + 2]? = some ys[j + 2] := List.getElem?_eq_getElem (by omega)
  have hd : ys[j + 3]? = some ys[j + 3] := List.getElem?_eq_getElem hlen
  obtain ⟨ha_l0, ha_h0, ha_l1, ha_h1, _⟩ := hp ha
  obtain ⟨hb_l1, hb_h1, hb_l2, hb_h2, hb_dir⟩ := hp hb
  obtain ⟨hc_l2, hc_h2, hc_l3, hc_h3, hc_dir⟩ := hp hc
  obtain ⟨hd_l3, hd_h3, _, _, _⟩ := hp hd
  have hbc_ne : ys[j + 1].dir ≠ ys[j + 2].dir := halt hb hc
  have hnot_q2_in_a : ¬ (ys[j].range.lo ≤ p (j + 2) ∧ p (j + 2) ≤ ys[j].range.hi) := by
    intro hmem
    have ht := canSeedCenter_of_mem_three ha hb hc hmem ⟨hb_l2, hb_h2⟩ ⟨hc_l2, hc_h2⟩
    rw [ht] at h0; cases h0
  have hnot_q3_in_b : ¬ (ys[j + 1].range.lo ≤ p (j + 3) ∧ p (j + 3) ≤ ys[j + 1].range.hi) := by
    intro hmem
    have ht := canSeedCenter_of_mem_three hb hc hd hmem ⟨hc_l3, hc_h3⟩ ⟨hd_l3, hd_h3⟩
    rw [ht] at h1; cases h1
  have hnot_q1_in_c : ¬ (ys[j + 2].range.lo ≤ p (j + 1) ∧ p (j + 1) ≤ ys[j + 2].range.hi) := by
    intro hmem
    have ht := canSeedCenter_of_mem_three ha hb hc ⟨ha_l1, ha_h1⟩ ⟨hb_l1, hb_h1⟩ hmem
    rw [ht] at h0; cases h0
  cases hdb : ys[j + 1].dir with
  | up =>
    have hdc : ys[j + 2].dir = .down := by cases hc' : ys[j + 2].dir <;> simp_all
    rw [hdb] at hb_dir; rw [hdc] at hc_dir
    have hq2_gt : ys[j].range.hi < p (j + 2) := by
      by_contra hle
      exact hnot_q2_in_a ⟨le_trans ha_l1 hb_dir, le_of_not_gt hle⟩
    have hq3_lt : p (j + 3) < ys[j + 1].range.lo := by
      by_contra hge
      exact hnot_q3_in_b ⟨le_of_not_gt hge, le_trans hc_dir hb_h2⟩
    exact hnot_q1_in_c ⟨le_trans hc_l3 (le_of_lt (lt_of_lt_of_le hq3_lt hb_l1)),
      le_trans (le_of_lt (lt_of_le_of_lt ha_h1 hq2_gt)) hc_h2⟩
  | down =>
    have hdc : ys[j + 2].dir = .up := by cases hc' : ys[j + 2].dir <;> simp_all
    rw [hdb] at hb_dir; rw [hdc] at hc_dir
    have hq2_lt : p (j + 2) < ys[j].range.lo := by
      by_contra hge
      exact hnot_q2_in_a ⟨le_of_not_gt hge, le_trans hb_dir ha_h1⟩
    have hq3_gt : ys[j + 1].range.hi < p (j + 3) := by
      by_contra hle
      exact hnot_q3_in_b ⟨le_trans hb_l2 hc_dir, le_of_not_gt hle⟩
    exact hnot_q1_in_c ⟨le_trans hc_l2 (le_of_lt (lt_of_lt_of_le hq2_lt ha_l1)),
      le_trans (le_of_lt (lt_of_le_of_lt hb_h1 hq3_gt)) hc_h3⟩

private theorem firstSeedFrom_props {ys : List (Seg P)} {start n : Nat}
    (h : firstSeedFrom ys start = some n) :
    start ≤ n ∧ n + 3 ≤ ys.length ∧ Center.CanSeedCenter ys n = true ∧
    ∀ m, start ≤ m → m < n → Center.CanSeedCenter ys m = false := by
  unfold firstSeedFrom at h
  have hmem := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at hmem
  obtain ⟨d, _, hdn⟩ := hmem
  have hsome := List.find?_some h
  cases hw : Center.window? ys n (n + 3) with
  | none => rw [hw] at hsome; cases hsome
  | some z =>
    have ⟨_, _, hlen, _, _⟩ := window?_start_stop hw
    have hcan : Center.CanSeedCenter ys n = true := by
      unfold Center.window? at hw
      have hle : ¬ n + 3 > ys.length := by omega
      have hex := extract_three ys (by omega : n + 2 < ys.length)
      simp only [hle, ↓reduceIte, hex] at hw
      split at hw
      · rename_i hsb
        unfold Center.CanSeedCenter
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega)]
        exact decide_eq_true hsb
      · cases hw
    refine ⟨by omega, hlen, hcan, ?_⟩
    intro m hlo hlt
    obtain ⟨p1, p2, heq_list, hnot_before⟩ := (List.find?_eq_some_iff_append.mp h).2
    have hm_mem : m ∈ (List.range (ys.length - start)).map (start + ·) := by
      simp only [List.mem_map, List.mem_range]
      exact ⟨m - start, by omega, by omega⟩
    rw [heq_list] at hm_mem
    simp only [List.mem_append, List.mem_cons] at hm_mem
    rcases hm_mem with h1 | rfl | h2
    · have hfalse := hnot_before m h1
      cases hcm : Center.CanSeedCenter ys m with
      | false => rfl
      | true =>
        exfalso
        unfold Center.CanSeedCenter at hcm
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
            List.getElem?_eq_getElem (by omega)] at hcm
        have hsb : (Center.seedBounds ys[m] ys[m + 1] ys[m + 2]).1 ≤
            (Center.seedBounds ys[m] ys[m + 1] ys[m + 2]).2 := of_decide_eq_true hcm
        have hex := extract_three ys (by omega : m + 2 < ys.length)
        have hw_some : (Center.window? ys m (m + 3)).isSome = true := by
          unfold Center.window?
          simp [show ¬ m + 3 > ys.length by omega, hex, hsb]
        rw [hw_some] at hfalse; cases hfalse
    · omega
    · have hpw : ((List.range (ys.length - start)).map (start + ·)).Pairwise (· < ·) :=
        List.Pairwise.map _ (fun _ _ h => by omega) List.pairwise_lt_range
      rw [heq_list] at hpw
      have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 m h2
      omega

/-- **A 项核心不可达定理（`sameLevelRule 0` 第 1 层严版行为 1 不可达）**：
    在满足 `Alternating ∧ SeamMonotone` 的段列（含 `sameLevelRule 0` 从任意 `Zigzag` 粗化出的第 1 层）上，
    `firstSeedFrom ys (k + 1) = some n` 必满足 `n ≤ k + 2`，因此绝不会跳过完整中间枢 `[m, m + 3)`（`m + 3 ≤ n`）。 -/
theorem firstSeedFrom_le_add_two_of_alt_seam {ys : List (Seg P)} {k n : Nat}
    (halt : Alternating ys) (hseam : SeamMonotone ys)
    (hfs : firstSeedFrom ys (k + 1) = some n) :
    n ≤ k + 2 := by
  obtain ⟨_, hlen, _, hmin⟩ := firstSeedFrom_props hfs
  by_contra hgt
  exact no_two_consecutive_nonseed_of_alt_seam halt hseam (by omega)
    (hmin (k + 1) (by omega) (by omega))
    (hmin (k + 2) (by omega) (by omega))

/-- 严版 `Prop1_ConsecutiveCenters` 在任意 `Alternating ∧ SeamMonotone` 段列上对 `.viaExpand` 与 `.viaThird` 均恒真。 -/
theorem prop1_strict_of_alt_seam {ys : List (Seg P)} {seed n m : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating ys) (hseam : SeamMonotone ys)
    (h : scanHitB? ys seed req = some hit)
    (hfs : firstSeedFrom ys (hit.k + 1) = some n)
    (hm_ge : hit.z.stop ≤ m) (hm_le : m + 3 ≤ n) :
    (Center.window? ys m (m + 3)).isNone = true := by
  exfalso
  have hle2 := firstSeedFrom_le_add_two_of_alt_seam halt hseam hfs
  obtain ⟨_, _, _, _, hstep, _⟩ := scanHitWith?_extract h
  obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
  have hk_le : hit.k ≤ hit.z.stop := by
    rcases hcases with ⟨_, ht, _⟩ | ⟨_, _, _, hgate, _, _⟩
    · obtain ⟨_, hpos, _⟩ := thirdShapeAt_props (thirdAt_props ht).2.2
      omega
    · unfold gateB at hgate
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
      exact hgate.1
  omega

/-- **A 项核心不可达定理（`sameLevelRule 0` 第 1 层与 `Zigzag` 上 `.viaThird` 行为 3 不可达）**：
    在满足 `Alternating ∧ SeamMonotone` 的段列上，只要 `.viaThird` 命中且 `hasExpansionAfter = true`，
    后枢必在同侧（`hasSameSideExpansionAfter = true`）。 -/
theorem viaThird_sameSide_of_alt_seam {ys : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating ys) (hseam : SeamMonotone ys)
    (h : scanHitB? ys seed req = some hit) (hb : hit.branch = .viaThird)
    (hexp : hit.hasExp = true) :
    hasSameSideExpansionAfter ys hit.z hit.side hit.k = true := by
  obtain ⟨_, _, _, _, hstep, _⟩ := scanHitWith?_extract h
  obtain ⟨leave, back, hk, hk1, _, _, _, hcases⟩ := scanStep_cases hstep
  rcases hcases with ⟨_, ht, hhexp⟩ | ⟨hcontra, _⟩
  · rw [hexp] at hhexp
    have hexp' : hasExpansionAfter ys hit.z hit.k = true := hhexp.symm
    unfold hasExpansionAfter at hexp'
    cases hfs : firstSeedFrom ys (hit.k + 1) with
    | none => rw [hfs] at hexp'; cases hexp'
    | some n =>
      rw [hfs] at hexp'
      simp only [List.any_eq_true, List.mem_range] at hexp'
      obtain ⟨extra, hextra_lt, hw_any⟩ := hexp'
      cases hw_nxt : Center.window? ys n (n + 3 + extra) with
      | none => rw [hw_nxt] at hw_any; cases hw_any
      | some nxt =>
        rw [hw_nxt] at hw_any
        simp only [Option.any_some] at hw_any
        have hle2 := firstSeedFrom_le_add_two_of_alt_seam halt hseam hfs
        obtain ⟨hn_ge, hn_len, _, hmin⟩ := firstSeedFrom_props hfs
        obtain ⟨_, _, leave', back', hk', hk1', hbd', hlu_b, hld_b, _⟩ :=
          thirdShapeAt_props (thirdAt_props ht).2.2
        rw [hk1] at hk1'; cases hk1'
        have hnxt_cover := (window?_start_stop hw_nxt).2.2.2.2
        have hget_nxt : ∀ off, off < 3 → ∃ s, ys[n + off]? = some s ∧
            s.range.lo ≤ nxt.core.lo ∧ nxt.core.hi ≤ s.range.hi := by
          intro off hoff
          have hdrop : (ys.drop n).take (3 + extra) = nxt.cover := by
            have heq : ys.extract n (n + 3 + extra) = (ys.drop n).take (3 + extra) := by
              rw [List.extract_eq_take_drop]
              congr 1; omega
            rw [← heq]; exact hnxt_cover
          have hlen_c : off < nxt.cover.length := by simp [Center.cover]; omega
          have hget_ys : ys[n + off]? = some nxt.cover[off] := by
            have h2 : ((ys.drop n).take (3 + extra))[off]? = some nxt.cover[off] := by
              rw [hdrop]; exact List.getElem?_eq_getElem hlen_c
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at h2
            exact h2
          refine ⟨nxt.cover[off], hget_ys, ?_, ?_⟩
          · match off with
            | 0 => exact le_trans (le_max_left _ _) (le_max_left _ _)
            | 1 => exact le_trans (le_max_right _ _) (le_max_left _ _)
            | 2 => exact le_max_right _ _
          · match off with
            | 0 => exact le_trans (min_le_left _ _) (min_le_left _ _)
            | 1 => exact le_trans (min_le_left _ _) (min_le_right _ _)
            | 2 => exact min_le_right _ _
        have hcore_up : hit.side = .up → hit.z.core.hi < nxt.core.lo := by
          intro hsd
          have hback_lu : hit.z.leavesUp back := hlu_b hsd
          have hback_dn : back.dir = .down := by rw [hbd', hsd]; rfl
          have hn_cases : n = hit.k + 1 ∨ n = hit.k + 2 := by omega
          rcases hn_cases with rfl | rfl
          · obtain ⟨s0, hs0, hlo, _⟩ := hget_nxt 0 (by omega)
            rw [Nat.add_zero, hk1] at hs0; cases hs0
            exact lt_of_lt_of_le hback_lu hlo
          · have hnonseed := hmin (hit.k + 1) (by omega) (by omega)
            obtain ⟨s1, hs1, hlo1, _⟩ := hget_nxt 1 (by omega)
            have hidx3 : hit.k + 2 + 1 = hit.k + 3 := by omega
            rw [hidx3] at hs1
            rcases hseam with rfl | ⟨p, hp⟩
            · simp at hn_len
            have hy1_get : ys[hit.k + 2]? = some ys[hit.k + 2] := List.getElem?_eq_getElem (by omega)
            obtain ⟨_, _, hb_l2, hb_h2, _⟩ := hp hk1
            obtain ⟨hy1_l2, hy1_h2, hy1_l3, hy1_h3, hy1_dir⟩ := hp hy1_get
            obtain ⟨hs1_l3, hs1_h3, _, _, _⟩ := hp hs1
            have hdir_ne : back.dir ≠ ys[hit.k + 2].dir := halt hk1 hy1_get
            have hy1_up : ys[hit.k + 2].dir = .up := by
              cases h' : ys[hit.k + 2].dir with
              | up => rfl
              | down => exfalso; exact hdir_ne (by rw [hback_dn, h'])
            rw [hy1_up] at hy1_dir
            have hnot_q2_in_s1 : ¬ (s1.range.lo ≤ p (hit.k + 2) ∧ p (hit.k + 2) ≤ s1.range.hi) := by
              intro hmem
              have ht' := canSeedCenter_of_mem_three hk1 hy1_get hs1 ⟨hb_l2, hb_h2⟩ ⟨hy1_l2, hy1_h2⟩ hmem
              rw [ht'] at hnonseed; cases hnonseed
            have hnot_q3_in_back : ¬ (back.range.lo ≤ p (hit.k + 3) ∧ p (hit.k + 3) ≤ back.range.hi) := by
              intro hmem
              have ht' := canSeedCenter_of_mem_three hk1 hy1_get hs1 hmem ⟨hy1_l3, hy1_h3⟩ ⟨hs1_l3, hs1_h3⟩
              rw [ht'] at hnonseed; cases hnonseed
            have hq3_gt : back.range.hi < p (hit.k + 3) := by
              by_contra hle
              exact hnot_q3_in_back ⟨le_trans hb_l2 hy1_dir, le_of_not_gt hle⟩
            have hq2_lt_s1lo : p (hit.k + 2) < s1.range.lo := by
              by_contra hge
              exact hnot_q2_in_s1 ⟨le_of_not_gt hge, le_trans (le_of_lt (lt_of_le_of_lt hb_h2 hq3_gt)) hs1_h3⟩
            exact lt_of_lt_of_le (lt_trans hback_lu (lt_of_le_of_lt hb_l2 hq2_lt_s1lo)) hlo1
        have hcore_dn : hit.side = .down → nxt.core.hi < hit.z.core.lo := by
          intro hsd
          have hback_ld : hit.z.leavesDown back := hld_b hsd
          have hback_up : back.dir = .up := by rw [hbd', hsd]; rfl
          have hn_cases : n = hit.k + 1 ∨ n = hit.k + 2 := by omega
          rcases hn_cases with rfl | rfl
          · obtain ⟨s0, hs0, _, hhi⟩ := hget_nxt 0 (by omega)
            rw [Nat.add_zero, hk1] at hs0; cases hs0
            exact lt_of_le_of_lt hhi hback_ld
          · have hnonseed := hmin (hit.k + 1) (by omega) (by omega)
            obtain ⟨s1, hs1, _, hhi1⟩ := hget_nxt 1 (by omega)
            have hidx3 : hit.k + 2 + 1 = hit.k + 3 := by omega
            rw [hidx3] at hs1
            rcases hseam with rfl | ⟨p, hp⟩
            · simp at hn_len
            have hy1_get : ys[hit.k + 2]? = some ys[hit.k + 2] := List.getElem?_eq_getElem (by omega)
            obtain ⟨_, _, hb_l2, hb_h2, _⟩ := hp hk1
            obtain ⟨hy1_l2, hy1_h2, hy1_l3, hy1_h3, hy1_dir⟩ := hp hy1_get
            obtain ⟨hs1_l3, hs1_h3, _, _, _⟩ := hp hs1
            have hdir_ne : back.dir ≠ ys[hit.k + 2].dir := halt hk1 hy1_get
            have hy1_dn : ys[hit.k + 2].dir = .down := by
              cases h' : ys[hit.k + 2].dir with
              | down => rfl
              | up => exfalso; exact hdir_ne (by rw [hback_up, h'])
            rw [hy1_dn] at hy1_dir
            have hnot_q2_in_s1 : ¬ (s1.range.lo ≤ p (hit.k + 2) ∧ p (hit.k + 2) ≤ s1.range.hi) := by
              intro hmem
              have ht' := canSeedCenter_of_mem_three hk1 hy1_get hs1 ⟨hb_l2, hb_h2⟩ ⟨hy1_l2, hy1_h2⟩ hmem
              rw [ht'] at hnonseed; cases hnonseed
            have hnot_q3_in_back : ¬ (back.range.lo ≤ p (hit.k + 3) ∧ p (hit.k + 3) ≤ back.range.hi) := by
              intro hmem
              have ht' := canSeedCenter_of_mem_three hk1 hy1_get hs1 hmem ⟨hy1_l3, hy1_h3⟩ ⟨hs1_l3, hs1_h3⟩
              rw [ht'] at hnonseed; cases hnonseed
            have hq3_lt : p (hit.k + 3) < back.range.lo := by
              by_contra hge
              exact hnot_q3_in_back ⟨le_of_not_gt hge, le_trans hy1_dir hb_h2⟩
            have hs1hi_lt_q2 : s1.range.hi < p (hit.k + 2) := by
              by_contra hle
              exact hnot_q2_in_s1 ⟨le_trans hs1_l3 (le_of_lt (lt_of_lt_of_le hq3_lt hb_l2)), le_of_not_gt hle⟩
            exact lt_of_le_of_lt hhi1 (lt_trans hs1hi_lt_q2 (lt_of_le_of_lt hb_h2 hback_ld))
        have hfold_core : ∀ (l : List (Seg P)) (acc : CoreHull P),
            (l.foldl (fun x s => ⟨x.core,
              ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
                le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
              le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
          intro l; induction l with
          | nil => intro acc; rfl
          | cons _ _ ih => intro acc; exact ih _
        have hzcore_z : hit.z.zZone.core = hit.z.core := hfold_core hit.z.zSegs _
        have hnxtcore_z : nxt.zZone.core = nxt.core := hfold_core nxt.zSegs _
        have hsame : sameSideExpands hit.side hit.z nxt = true := by
          unfold expandsWith at hw_any
          unfold sameSideExpands
          cases hrp : relPos hit.z.zZone nxt.zZone with
          | separatedUp => rw [hrp] at hw_any; cases hw_any
          | separatedDown => rw [hrp] at hw_any; cases hw_any
          | coresOverlap => rw [hrp] at hw_any; cases hw_any
          | expansionUp =>
            cases hd : hit.side with
            | up => rfl
            | down =>
              exfalso
              have hcd := hcore_dn hd
              unfold relPos at hrp
              split at hrp; · cases hrp
              split at hrp; · cases hrp
              split at hrp
              · rename_i hgu
                unfold gapUp at hgu
                rw [hzcore_z, hnxtcore_z] at hgu
                exact lt_irrefl hit.z.core.hi (lt_trans hgu (lt_of_le_of_lt nxt.core.ordered
                  (lt_of_lt_of_le hcd hit.z.core.ordered)))
              · split at hrp <;> cases hrp
          | expansionDown =>
            cases hd : hit.side with
            | down => rfl
            | up =>
              exfalso
              have hcu := hcore_up hd
              unfold relPos at hrp
              split at hrp; · cases hrp
              split at hrp; · cases hrp
              split at hrp; · cases hrp
              split at hrp
              · rename_i hgd
                unfold gapDown gapUp at hgd
                rw [hzcore_z, hnxtcore_z] at hgd
                exact lt_irrefl hit.z.core.hi (lt_trans hcu (lt_of_le_of_lt nxt.core.ordered
                  (lt_of_lt_of_le hgd hit.z.core.ordered)))
              · cases hrp
        unfold hasSameSideExpansionAfter
        rw [hfs]
        simp only [List.any_eq_true, List.mem_range]
        exact ⟨extra, hextra_lt, by rw [hw_nxt]; exact hsame⟩
  · rw [hb] at hcontra; cases hcontra

/-- **底层交替共端全性质定理**：
    在 `Alternating xs ∧ Joined xs` 上，`scanHitB? xs seed req = some hit` 必满足：
    1. 必走 `.viaThird`（不走 `.viaExpand`）；
    2. `hit.k + 1 = hit.z.stop`（不会在 `k = z.stop` 命中）；
    3. `hit.hasExp = true → hasSameSideExpansionAfter xs hit.z hit.side hit.k = true`。 -/
theorem zigzag_hit_props {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (h : scanHitB? xs seed req = some hit) :
    hit.branch = .viaThird ∧ hit.k + 1 = hit.z.stop ∧
      (hit.hasExp = true → hasSameSideExpansionAfter xs hit.z hit.side hit.k = true) := by
  have hbr : hit.branch = .viaThird := by
    cases hb : hit.branch with
    | viaThird => rfl
    | viaExpand =>
      exfalso
      obtain ⟨_, _, _, _, hstep, _⟩ := scanHitWith?_extract h
      obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
      rcases hcases with ⟨hc, _⟩ | ⟨_, _, hreq, _, _, _⟩
      · rw [hb] at hc; cases hc
      · subst hreq
        exact expandB_unreachable_on_zigzag halt hjoin h hb
  have hsame : hit.hasExp = true → hasSameSideExpansionAfter xs hit.z hit.side hit.k = true :=
    fun hexp => viaThird_sameSide_of_alt_seam halt (seamMonotone_of_joined hjoin) h hbr hexp
  have hk_stop : hit.k + 1 = hit.z.stop := by
    obtain ⟨hw, _, _, _, hstep, _⟩ := scanHitWith?_extract h
    obtain ⟨_, _, _, _, _, _, _, hcases⟩ := scanStep_cases hstep
    rcases hcases with ⟨_, ht, _⟩ | ⟨hc, _⟩
    · obtain ⟨_, hfs, hsh⟩ := thirdAt_props ht
      obtain ⟨hex, hpos, _, _, _, _, _, _, _, stopSeg, hstop, hlu_s, hld_s⟩ := thirdShapeAt_props hsh
      rcases hpos with h1 | h2
      · exact h1
      · exfalso
        have ⟨hstart, hstop_eq, hjlen, hi3, _⟩ := window?_start_stop hw
        have hpm_lt : hit.z.stop - 1 < xs.length := by omega
        have hprev_get : xs[hit.z.stop - 1]? = some xs[hit.z.stop - 1] := List.getElem?_eq_getElem hpm_lt
        have hprev_mem : xs[hit.z.stop - 1] ∈ hit.z.cover := by
          rw [← hex]
          have hlen_ex : (xs.extract hit.z.start hit.z.stop).length = hit.z.stop - hit.z.start := by
            rw [length_extract_eq]; omega
          have hget_ex : (xs.extract hit.z.start hit.z.stop)[hit.z.stop - 1 - hit.z.start]? = some xs[hit.z.stop - 1] := by
            rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
            have : hit.z.start + (hit.z.stop - 1 - hit.z.start) = hit.z.stop - 1 := by omega
            rw [this, hprev_get]
          have hmem' := List.getElem_mem (l := xs.extract hit.z.start hit.z.stop)
            (n := hit.z.stop - 1 - hit.z.start) (by omega)
          have heq' : (xs.extract hit.z.start hit.z.stop)[hit.z.stop - 1 - hit.z.start] = xs[hit.z.stop - 1] := by
            have := List.getElem?_eq_getElem (l := xs.extract hit.z.start hit.z.stop)
              (i := hit.z.stop - 1 - hit.z.start) (by omega)
            rw [hget_ex] at this; exact (Option.some.inj this).symm
          rw [← heq']; exact hmem'
        have hov_prev : overlaps hit.z.core xs[hit.z.stop - 1].range := center_mem_cover_overlaps hprev_mem
        have hstop_idx : (hit.z.stop - 1) + 1 = hit.z.stop := by omega
        have hstop_get : xs[(hit.z.stop - 1) + 1]? = some stopSeg := by rw [hstop_idx]; exact hstop
        have hdir_ne : xs[hit.z.stop - 1].dir ≠ stopSeg.dir := halt hprev_get hstop_get
        have hjoined_eq : xs[hit.z.stop - 1].zigEnd = stopSeg.zigStart := hjoin hprev_get hstop_get
        have hsh_prev : hit.z.thirdShapeAt hit.side xs (hit.z.stop - 1) = true := by
          unfold Center.thirdShapeAt
          rw [hex, hprev_get, hstop_get]
          simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
          cases hd : hit.side with
          | up =>
            have hlv := hlu_s hd
            have hprev_lo : xs[hit.z.stop - 1].range.lo ≤ hit.z.core.hi :=
              le_trans (le_max_right _ _) (le_trans hov_prev (min_le_left _ _))
            have hstop_ge : stopSeg.range.lo ≤ stopSeg.zigStart := by
              cases hsd : stopSeg.dir <;> simp [Seg.zigStart, hsd, stopSeg.range.ordered]
            have hlt : xs[hit.z.stop - 1].range.lo < xs[hit.z.stop - 1].zigEnd :=
              lt_of_le_of_lt hprev_lo (lt_of_lt_of_le hlv (hjoined_eq ▸ hstop_ge))
            have hprev_up : xs[hit.z.stop - 1].dir = .up := by
              cases hpd : xs[hit.z.stop - 1].dir with
              | up => rfl
              | down => simp [Seg.zigEnd, hpd] at hlt
            have hstop_dn : stopSeg.dir = .down := by
              cases hsd : stopSeg.dir with
              | down => rfl
              | up => exfalso; exact hdir_ne (by rw [hprev_up, hsd])
            have hprev_hi : hit.z.core.hi < xs[hit.z.stop - 1].range.hi := by
              have : xs[hit.z.stop - 1].zigEnd = xs[hit.z.stop - 1].range.hi := by simp [Seg.zigEnd, hprev_up]
              rw [← this, hjoined_eq]; exact lt_of_lt_of_le hlv hstop_ge
            simp [hstop_idx, hprev_hi, hstop_dn, hlv]
          | down =>
            have hlv := hld_s hd
            have hprev_hi : hit.z.core.lo ≤ xs[hit.z.stop - 1].range.hi :=
              le_trans (le_max_left _ _) (le_trans hov_prev (min_le_right _ _))
            have hstop_le : stopSeg.zigStart ≤ stopSeg.range.hi := by
              cases hsd : stopSeg.dir <;> simp [Seg.zigStart, hsd, stopSeg.range.ordered]
            have hlt : xs[hit.z.stop - 1].zigEnd < xs[hit.z.stop - 1].range.hi :=
              lt_of_le_of_lt (hjoined_eq ▸ hstop_le) (lt_of_lt_of_le hlv hprev_hi)
            have hprev_dn : xs[hit.z.stop - 1].dir = .down := by
              cases hpd : xs[hit.z.stop - 1].dir with
              | down => rfl
              | up => simp [Seg.zigEnd, hpd] at hlt
            have hstop_up : stopSeg.dir = .up := by
              cases hsd : stopSeg.dir with
              | up => rfl
              | down => exfalso; exact hdir_ne (by rw [hprev_dn, hsd])
            have hprev_lo : xs[hit.z.stop - 1].range.lo < hit.z.core.lo := by
              have : xs[hit.z.stop - 1].zigEnd = xs[hit.z.stop - 1].range.lo := by simp [Seg.zigEnd, hprev_dn]
              rw [← this, hjoined_eq]; exact lt_of_le_of_lt hstop_le hlv
            simp [hstop_idx, hprev_lo, hstop_up, hlv]
        unfold Center.firstShapeIndex? at hfs
        simp [List.find?, hsh_prev] at hfs
        omega
    · rw [hbr] at hc; cases hc
  exact ⟨hbr, hk_stop, hsame⟩

/-- 辅助：`Zigzag P` 蕴含 `Alternating` 与 `Joined`。 -/
theorem zigzag_alt_and_joined (z : Zigzag P) :
    Alternating z.val.items ∧ Joined z.val.items := by
  refine ⟨?_, ?_⟩
  · intro n a b ha hb
    have hch := List.isChain_iff_getElem.mp z.val.alternating
    have hlt : n + 1 < z.val.items.length := getElem?_eq_some_lt hb
    have ha' : z.val.items[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hb' : z.val.items[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb)
    rw [← ha', ← hb']
    exact hch n hlt
  · intro n a b ha hb
    have hlt : n + 1 < z.val.items.length := getElem?_eq_some_lt hb
    have hmem : (a, b) ∈ z.val.items.zip z.val.items.tail := by
      have ha' : z.val.items[n] = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
      have hb' : z.val.items[n + 1] = b := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb)
      have hlt_zip : n < (z.val.items.zip z.val.items.tail).length := by
        simp [List.length_zip, List.length_tail]; omega
      have hget : (z.val.items.zip z.val.items.tail)[n] = (a, b) := by
        simp [List.getElem_zip, List.getElem_tail, ha', hb']
      rw [← hget]
      exact List.getElem_mem hlt_zip
    exact z.property (a, b) hmem

private theorem idxOf_range_eq {n j : Nat} (hj : j ≤ n) :
    (List.range (n + 1)).idxOf j = j := by
  have hnd : (List.range (n + 1)).Nodup := List.nodup_range
  have hlt : j < (List.range (n + 1)).length := by simp; omega
  have hget : (List.range (n + 1))[j] = j := List.getElem_range hlt
  have hidx := List.Nodup.idxOf_getElem hnd j hlt
  rwa [hget] at hidx

private theorem sl0_cuts_step3 {base : List (Seg P)} {cuts : List Nat} {k0 : Nat}
    (hhead : cuts.head? = some k0)
    (hall : ∀ p ∈ cuts.zip cuts.tail, p.2 = p.1 + 3 ∧ (Center.window? base p.1 p.2).isSome = true) :
    ∀ i (hi : i < cuts.length), cuts[i] = k0 + 3 * i ∧
      (i + 1 < cuts.length → (Center.window? base (k0 + 3 * i) (k0 + 3 * i + 3)).isSome = true) := by
  induction cuts generalizing k0 with
  | nil => simp at hhead
  | cons c rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      refine ⟨by simp, fun hi1 => by simp at hi1⟩
    | cons c1 rest' =>
      have h0 : (c, c1) ∈ (c :: c1 :: rest').zip (c1 :: rest') := by simp
      obtain ⟨hc1_eq, hw0⟩ := hall (c, c1) h0
      dsimp only at hc1_eq hw0
      have hrest : ∀ p ∈ (c1 :: rest').zip rest', p.2 = p.1 + 3 ∧ (Center.window? base p.1 p.2).isSome = true := by
        intro p hp; exact hall p (by simp [hp])
      have ih' := ih (k0 := c1) rfl hrest
      intro i hi
      cases i with
      | zero =>
        rw [hc1_eq] at hw0
        refine ⟨by simp, fun _ => by simpa using hw0⟩
      | succ i' =>
        have hi' : i' < (c1 :: rest').length := by simp at hi ⊢; omega
        obtain ⟨heq', hw'⟩ := ih' i' hi'
        refine ⟨by simp only [List.getElem_cons_succ]; omega, ?_⟩
        intro hi1
        have hi1' : i' + 1 < (c1 :: rest').length := by simp at hi1 ⊢; omega
        have hw1 := hw' hi1'
        have ha1 : c1 + 3 * i' = c + 3 * (i' + 1) := by omega
        rwa [ha1] at hw1

private theorem canSeed_of_window?_isSome {xs : List (Seg P)} {i : Nat}
    (h : (Center.window? xs i (i + 3)).isSome = true) :
    Center.CanSeedCenter xs i = true ∧ i + 3 ≤ xs.length := by
  cases hw : Center.window? xs i (i + 3) with
  | none => rw [hw] at h; cases h
  | some z =>
    have ⟨_, _, hlen, _, _⟩ := window?_start_stop hw
    refine ⟨?_, hlen⟩
    unfold Center.window? at hw
    have hgt : ¬ i + 3 > xs.length := by omega
    have hex := extract_three xs (by omega : i + 2 < xs.length)
    simp only [hgt, ↓reduceIte, hex] at hw
    split at hw
    · rename_i hsb
      unfold Center.CanSeedCenter
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega)]
      exact decide_eq_true hsb
    · cases hw

private theorem mapM_option_getElem? {α β : Type _} {f : α → Option β} {l : List α} {ys : List β}
    (h : l.mapM f = some ys) :
    ys.length = l.length ∧ ∀ i (hi : i < l.length), f l[i] = ys[i]? := by
  induction l generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons a t ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa] at h
      cases hmt : t.mapM f with
      | none => simp [hmt] at h
      | some bs =>
        simp only [hmt, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := ih hmt
        refine ⟨by simp [hlen], ?_⟩
        intro i hi
        cases i with
        | zero => simp [hfa]
        | succ i' => exact hget i' (by simp at hi; omega)

/-- **端到端塔桥接定理（`sameLevelRule 0` 合法塔第 1 层不变量）**：
    对任意底层折线 `base : Zigzag P` 与任意委托子规则 `sub`，
    任何合法的 `LevelTower (sameLevelRule 0 sub) .firstSegment base.toAltSeq` 若至少有 1 层切点，
    其第 1 层粗化段列 `ys` 必满足 `Alternating ys ∧ SeamMonotone ys`，
    从而直接套用 `prop1_strict_of_alt_seam` 与 `viaThird_sameSide_of_alt_seam`。 -/
theorem sl0_tower_level1_alt_seam {P : Type} [LinearOrder P] (sub : BlockRule.{0})
    (base : Zigzag P) (t : LevelTower (sameLevelRule 0 sub) .firstSegment base.toAltSeq)
    (hvalid : ValidDecomp t = true)
    {st0 top : Stage P} {cuts0 : List Nat} {rest : List (Stage P × List Nat)}
    (hstages : t.stages? = some ((st0, cuts0) :: rest, top)) :
    let ys := match rest with | [] => top.items | (st1, _) :: _ => st1.items
    Alternating ys ∧ SeamMonotone ys := by
  have ⟨halt_b, hjoin_b⟩ := zigzag_alt_and_joined base
  have hstages_orig := hstages
  unfold LevelTower.stages? LevelTower.cuts at hstages
  cases hrows : t.partition.rows with
  | nil => simp [hrows, realize] at hstages
  | cons row0 rows' =>
    rw [hrows] at hstages
    simp only [List.map_cons, realize, bind, Option.bind] at hstages
    cases hasc : (Stage.bottom base.toAltSeq).ascend .firstSegment row0.marks with
    | none => simp [hasc] at hstages
    | some pair1 =>
      obtain ⟨lc0, up1⟩ := pair1
      simp only [hasc] at hstages
      cases hreal' : realize .firstSegment up1 (rows'.map CutChain.marks) with
      | none => simp [hreal'] at hstages
      | some pair2 =>
        obtain ⟨lv', top'⟩ := pair2
        simp only [hreal', Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hstages
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hstages
        have hys_eq : (match (generalizing := false) lv' with | [] => top'.items | (st1, _) :: _ => st1.items) = up1.items := by
          cases rows' with
          | nil =>
            simp [realize] at hreal'
            obtain ⟨rfl, rfl⟩ := hreal'
            rfl
          | cons row1 rows'' =>
            simp only [List.map_cons, realize, bind, Option.bind] at hreal'
            cases ha1 : up1.ascend .firstSegment row1.marks with
            | none => simp [ha1] at hreal'
            | some p1 =>
              obtain ⟨c1, u2⟩ := p1
              simp only [ha1] at hreal'
              cases hr2 : realize .firstSegment u2 (rows''.map CutChain.marks) with
              | none => simp [hr2] at hreal'
              | some p2 =>
                obtain ⟨l2, t2⟩ := p2
                simp only [hr2, Option.some.injEq, Prod.mk.injEq] at hreal'
                obtain ⟨rfl, rfl⟩ := hreal'
                rfl
        dsimp only
        rw [hys_eq]
        unfold Stage.ascend Stage.bottom at hasc
        simp only [bind, Option.bind] at hasc
        by_cases hbad : (row0.marks.length < 2 || !(row0.marks.all fun j => (List.range (base.toAltSeq.items.length + 1)).contains j)) = true
        · simp only [hbad, ↓reduceIte] at hasc; cases hasc
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hasc
          have hlc0 : row0.marks.map (fun j => (List.range (base.toAltSeq.items.length + 1)).idxOf j) = row0.marks := by
            conv_rhs => rw [← List.map_id row0.marks]
            apply List.map_congr_left
            intro j hj
            exact idxOf_range_eq (row0.bounded j hj)
          rw [hlc0] at hasc
          cases hmapM : (row0.marks.zip row0.marks.tail).mapM (fun p => BlockRule.coarsen base.toAltSeq.items p.1 p.2 .firstSegment) with
          | none => simp [hmapM] at hasc
          | some blocks =>
            simp only [hmapM, Option.some.injEq, Prod.mk.injEq] at hasc
            obtain ⟨rfl, rfl⟩ := hasc
            unfold ValidDecomp at hvalid
            rw [hstages_orig] at hvalid
            simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at hvalid
            have hrow0_ok := List.all_eq_true.mp hvalid.1
            have hall_step : ∀ p ∈ row0.marks.zip row0.marks.tail,
                p.2 = p.1 + 3 ∧ (Center.window? base.val.items p.1 p.2).isSome = true := by
              intro p hp
              obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp
              have hmem_z : (p, idx) ∈ (row0.marks.zip row0.marks.tail).zipIdx := by
                have hlt_z : idx < ((row0.marks.zip row0.marks.tail).zipIdx).length := by
                  rw [List.length_zipIdx]; exact hidx
                have hgz : ((row0.marks.zip row0.marks.tail).zipIdx)[idx] = (p, idx) := by
                  simp [List.getElem_zipIdx, hget]
                rw [← hgz]; exact List.getElem_mem hlt_z
              have hrank := hrow0_ok (p, idx) hmem_z
              unfold sameLevelRule Stage.bottom Zigzag.toAltSeq at hrank
              simp only [Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hrank
              split at hrank
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                exact hcond
              · cases hrank
            have hanch : row0.marks.head? = some 0 := t.anchored row0 (by rw [hrows]; simp)
            have hstep3 := sl0_cuts_step3 hanch hall_step
            obtain ⟨hlen_b, hget_b⟩ := mapM_option_getElem? hmapM
            have hlen_zip : (row0.marks.zip row0.marks.tail).length = row0.marks.length - 1 := by
              simp [List.length_zip, List.length_tail]
            have hlen_mul : blocks.length * 3 ≤ base.val.items.length := by
              by_cases hbl : blocks.length = 0
              · simp [hbl]
              · have hlast_lt : blocks.length < row0.marks.length := by omega
                have hlast_eq := (hstep3 blocks.length hlast_lt).1
                have hlast_mem : row0.marks[blocks.length] ∈ row0.marks := List.getElem_mem hlast_lt
                have hbd := row0.bounded _ hlast_mem
                simp [Zigzag.toAltSeq] at hbd
                omega
            apply sl0_coarsen_alt_and_seamMonotone halt_b hjoin_b hlen_mul
            intro i hi
            have hi_zip : i < (row0.marks.zip row0.marks.tail).length := by omega
            have hi_m : i < row0.marks.length := by omega
            have hi1_m : i + 1 < row0.marks.length := by omega
            have hzip_get : (row0.marks.zip row0.marks.tail)[i] = (3 * i, 3 * i + 3) := by
              simp only [List.getElem_zip, List.getElem_tail, Prod.mk.injEq]
              have h1 := (hstep3 i hi_m).1
              have h2 := (hstep3 (i + 1) hi1_m).1
              omega
            have hcoar_i := hget_b i hi_zip
            rw [hzip_get] at hcoar_i
            have hwin_i := (hstep3 i hi_m).2 hi1_m
            simp only [Nat.zero_add] at hwin_i
            exact ⟨(canSeed_of_window?_isSome hwin_i).1, hcoar_i⟩

end SameLevel0AndZigzagInvariants

end ChanExplore.NoCapUpper
