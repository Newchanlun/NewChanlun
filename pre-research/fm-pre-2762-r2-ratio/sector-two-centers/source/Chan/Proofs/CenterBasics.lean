module

public import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals
import Chan.Proofs.AltBasics

namespace Chan.Proofs.CenterBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

@[expose] public section

/-! ## 辅助定义 -/

/-- 取第 0、2、4 等偶数位的项。 -/
def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

end

private def hullStep (x : CoreHull P) (s : Seg P) : CoreHull P :=
  ⟨x.core,
    ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
      le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
    le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩

private theorem foldl_hullStep_core (x : CoreHull P) (l : List (Seg P)) :
    (l.foldl hullStep x).core = x.core := by
  induction l generalizing x with
  | nil => rfl
  | cons s ss ih => exact ih (hullStep x s)

private theorem foldl_hullStep_hull (x : CoreHull P) (l : List (Seg P)) :
    (l.foldl hullStep x).hull = hullInterval x.hull (l.map (·.range)) := by
  induction l generalizing x with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.foldl_cons, List.map_cons, hullInterval]
    exact ih (hullStep x s)

private theorem dir_eq_of_ne_ne {d a b : Dir} (ha : a ≠ d) (hb : a ≠ b) : b = d := by
  cases d <;> cases a <;> cases b <;> simp_all

private theorem filter_dir_eq_evens {d : Dir} :
    ∀ (xs : List (Seg P)),
      xs.IsChain (fun a b => a.dir ≠ b.dir) →
      (∀ a t, xs = a :: t → a.dir = d) →
      xs.filter (fun s => decide (s.dir = d)) = evens xs
  | [], _, _ => rfl
  | [a], _, hhead => by
    have ha : a.dir = d := hhead a [] rfl
    simp [evens, ha]
  | a :: b :: t, hchain, hhead => by
    have ha : a.dir = d := hhead a (b :: t) rfl
    have hab : a.dir ≠ b.dir := (List.isChain_cons_cons.mp hchain).1
    have hbd : b.dir ≠ d := fun h => hab (ha.trans h.symm)
    have hbt : (b :: t).IsChain (fun x y => x.dir ≠ y.dir) := (List.isChain_cons_cons.mp hchain).2
    have ht_chain : t.IsChain (fun x y => x.dir ≠ y.dir) := List.IsChain.tail hbt
    have ht_head : ∀ c rest, t = c :: rest → c.dir = d := by
      intro c rest htc
      subst htc
      have hbc : b.dir ≠ c.dir := (List.isChain_cons_cons.mp hbt).1
      exact dir_eq_of_ne_ne hbd hbc
    simp only [List.filter_cons, ha, decide_true, hbd, decide_false, evens]
    exact congrArg (a :: ·) (filter_dir_eq_evens t ht_chain ht_head)

private theorem isChain_drop {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.IsChain R) (n : Nat) : (xs.drop n).IsChain R := by
  induction n generalizing xs with
  | zero => simpa using h
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a t => simpa using ih (List.IsChain.tail h)

private theorem isChain_take {α : Type _} {R : α → α → Prop} {xs : List α}
    (h : xs.IsChain R) (n : Nat) : (xs.take n).IsChain R := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a t =>
      cases n with
      | zero => simp
      | succ m =>
        cases t with
        | nil => simp
        | cons b rest =>
          obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
          simpa using List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩

private theorem stop_ge_three (z : Center P) : z.start + 3 ≤ z.stop := by
  simp only [Center.stop, Center.cover, List.length_cons]
  omega

private theorem extract_succ_eq_append {α : Type _} {xs : List α} {i j : Nat} {s : α}
    (hij : i ≤ j) (hs : xs[j]? = some s) :
    xs.extract i (j + 1) = xs.extract i j ++ [s] := by
  obtain ⟨hj, hjs⟩ := List.getElem?_eq_some_iff.mp hs
  apply List.ext_getElem
  · simp [List.extract]
    omega
  · intro n hn _
    simp only [List.extract, List.length_take, List.length_drop] at hn
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    by_cases hlt : n < j - i
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      have hidx : i + n = j := by omega
      simp [hidx, hjs]

private theorem extract_three_eq {α : Type _} {xs : List α} {i : Nat} {a b c : α}
    (ha : xs[i]? = some a) (hb : xs[i + 1]? = some b) (hc : xs[i + 2]? = some c) :
    xs.extract i (i + 3) = [a, b, c] := by
  obtain ⟨h0, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨h1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨h2, hc'⟩ := List.getElem?_eq_some_iff.mp hc
  apply List.ext_getElem
  · simp [List.extract]
    omega
  · intro n hn _
    simp only [List.extract, List.length_take, List.length_drop] at hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · simp [List.extract, ha']
    · simp [List.extract, hb']
    · simp [List.extract, hc']

public section

/-! ## 一、核与两种外缘 -/

theorem zone_core (z : Center P) : z.zone.core = z.core :=
  foldl_hullStep_core ⟨z.core, z.core, le_refl _, le_refl _⟩ z.cover

theorem zZone_core (z : Center P) : z.zZone.core = z.core :=
  foldl_hullStep_core ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs

theorem seed_contains_core (z : Center P) :
    z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_max_right _ _
  · exact min_le_right _ _

theorem cover_overlaps_core (z : Center P) : ∀ s ∈ z.cover, overlaps z.core s.range := by
  intro s hs
  obtain ⟨ha, hb, hc⟩ := seed_contains_core z
  simp only [Center.cover, List.mem_cons] at hs
  rcases hs with rfl | rfl | rfl | hm
  · exact (Chan.Proofs.OrderIntervals.overlaps_comm z.a.range z.core).mp
      (Chan.Proofs.OrderIntervals.overlaps_of_contains ha)
  · exact (Chan.Proofs.OrderIntervals.overlaps_comm z.b.range z.core).mp
      (Chan.Proofs.OrderIntervals.overlaps_of_contains hb)
  · exact (Chan.Proofs.OrderIntervals.overlaps_comm z.c.range z.core).mp
      (Chan.Proofs.OrderIntervals.overlaps_of_contains hc)
  · exact z.extension s hm

theorem zone_hull_eq (z : Center P) :
    z.zone.hull = hullInterval z.core (z.cover.map (·.range)) :=
  foldl_hullStep_hull ⟨z.core, z.core, le_refl _, le_refl _⟩ z.cover

theorem zZone_hull_eq (z : Center P) :
    z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) :=
  foldl_hullStep_hull ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs

theorem zone_hull_eq_cover_hull (z : Center P) :
    z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by
  rw [zone_hull_eq]
  apply Chan.Proofs.OrderIntervals.contains_antisymm
  · apply Chan.Proofs.OrderIntervals.hullInterval_least
    · exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem z.core (z.cover.map (·.range))
        (List.mem_map_of_mem (f := (·.range)) (a := z.a) (by simp [Center.cover]))
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem z.core (z.cover.map (·.range))
        (List.mem_map_of_mem (List.mem_cons_of_mem z.a hs))
  · apply Chan.Proofs.OrderIntervals.hullInterval_least
    · exact Chan.Proofs.OrderIntervals.contains_trans
        (Chan.Proofs.OrderIntervals.hullInterval_contains_head z.a.range _)
        (seed_contains_core z).1
    · intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact Chan.Proofs.OrderIntervals.hullInterval_contains_head z.a.range _
      · exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem z.a.range _
          (List.mem_map_of_mem hs')

theorem zone_hull_contains_cover (z : Center P) :
    ∀ s ∈ z.cover, z.zone.hull.contains s.range := by
  intro s hs
  rw [zone_hull_eq]
  exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem z.core (z.cover.map (·.range))
    (List.mem_map_of_mem hs)

theorem zZone_hull_contains_zSegs (z : Center P) :
    ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by
  intro s hs
  rw [zZone_hull_eq]
  exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem z.core (z.zSegs.map (·.range))
    (List.mem_map_of_mem hs)

theorem zZone_hull_contains_core (z : Center P) : z.zZone.hull.contains z.core := by
  rw [zZone_hull_eq]
  exact Chan.Proofs.OrderIntervals.hullInterval_contains_head z.core _

theorem zone_hull_contains_zZone_hull (z : Center P) : z.zone.hull.contains z.zZone.hull := by
  rw [zZone_hull_eq]
  apply Chan.Proofs.OrderIntervals.hullInterval_least
  · rw [zone_hull_eq]
    exact Chan.Proofs.OrderIntervals.hullInterval_contains_head z.core _
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact zone_hull_contains_cover z s (List.mem_of_mem_filter hs)

theorem zone_hull_minimal (z : Center P) (b : Bar P) (h : ∀ s ∈ z.cover, b.contains s.range) :
    b.contains z.zone.hull := by
  rw [zone_hull_eq_cover_hull]
  apply Chan.Proofs.OrderIntervals.hullInterval_least
  · exact h z.a (by simp [Center.cover])
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact h s (List.mem_cons_of_mem z.a hs)

theorem zZone_hull_minimal (z : Center P) (b : Bar P)
    (h : ∀ s ∈ z.zSegs, b.contains s.range) : b.contains z.zZone.hull := by
  rw [zZone_hull_eq]
  apply Chan.Proofs.OrderIntervals.hullInterval_least
  · have ha : z.a ∈ z.zSegs := by simp [Center.zSegs, Center.cover]
    exact Chan.Proofs.OrderIntervals.contains_trans (h z.a ha) (seed_contains_core z).1
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact h s hs

/-! ## 二、Z 走势段 -/

theorem a_mem_zSegs (z : Center P) : z.a ∈ z.zSegs := by
  simp [Center.zSegs, Center.cover]

theorem zSegs_sublist (z : Center P) : z.zSegs.Sublist z.cover :=
  List.filter_sublist

theorem mem_zSegs_iff (z : Center P) (s : Seg P) :
    s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by
  simp [Center.zSegs]

theorem zSegs_eq_evens_of_alternating (z : Center P)
    (h : z.cover.IsChain (fun a b => a.dir ≠ b.dir)) : z.zSegs = evens z.cover :=
  filter_dir_eq_evens z.cover h (by
    intro a t hat
    simp only [Center.cover, List.cons.injEq] at hat
    rw [hat.1])

theorem window?_cover {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : window? xs i j = some z) : z.start = i ∧ z.cover = xs.extract i j := by
  unfold window? at h
  split at h
  · contradiction
  · split at h
    · rename_i a b c tail he
      split at h
      · split at h
        · simp at h
          subst h
          exact ⟨rfl, he.symm⟩
        · contradiction
      · contradiction
    · contradiction

theorem window?_cover_alternating (s : AltSeq P) {i j : Nat} {z : Center P}
    (h : window? s.items i j = some z) :
    z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by
  rw [(window?_cover h).2]
  exact isChain_take (isChain_drop s.alternating i) (j - i)

theorem window?_zSegs_eq_evens (s : AltSeq P) {i j : Nat} {z : Center P}
    (h : window? s.items i j = some z) : z.zSegs = evens (s.items.extract i j) := by
  rw [zSegs_eq_evens_of_alternating z (window?_cover_alternating s h), (window?_cover h).2]

/-! ## 三、第三类事件的定位 -/

theorem thirdShapeAt_up_iff (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt .up xs k = true ↔
      xs.extract z.start z.stop = z.cover ∧
      ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp leave)) ∧ z.thirdBuyEvent leave back := by
  unfold Center.thirdShapeAt
  cases h1 : xs[k]? with
  | none => simp
  | some leave =>
    cases h2 : xs[k + 1]? with
    | none => simp
    | some back =>
      simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem thirdShapeAt_down_iff (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt .down xs k = true ↔
      xs.extract z.start z.stop = z.cover ∧
      ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown leave)) ∧ z.thirdSellEvent leave back := by
  unfold Center.thirdShapeAt
  cases h1 : xs[k]? with
  | none => simp
  | some leave =>
    cases h2 : xs[k + 1]? with
    | none => simp
    | some back =>
      simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem thirdShapeAt_position {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) : k + 1 = z.stop ∨ k = z.stop := by
  cases d with
  | up =>
    obtain ⟨_, _, _, _, _, hpos, _⟩ := (thirdShapeAt_up_iff z xs k).mp h
    rcases hpos with h1 | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  | down =>
    obtain ⟨_, _, _, _, _, hpos, _⟩ := (thirdShapeAt_down_iff z xs k).mp h
    rcases hpos with h1 | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2

theorem thirdAt_imp_thirdShapeAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.thirdShapeAt d xs k = true := by
  unfold Center.thirdAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact List.find?_some h.2

theorem thirdAt_imp_start_add_three_le {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.start + 3 ≤ k := by
  unfold Center.thirdAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.1

theorem thirdAt_imp_first {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : ∀ j, j < k → z.thirdShapeAt d xs j = false := by
  intro j hjk
  cases hj : z.thirdShapeAt d xs j with
  | false => rfl
  | true =>
    exfalso
    have hstop := stop_ge_three z
    have hpos_j := thirdShapeAt_position hj
    have hpos_k := thirdShapeAt_position (thirdAt_imp_thirdShapeAt h)
    have hjs : j = z.stop - 1 := by omega
    have hks : k = z.stop := by omega
    unfold Center.thirdAt Center.firstShapeIndex? at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [hjs] at hj
    simp only [List.find?_cons, hj, hks, Option.some.injEq] at h
    omega

theorem thirdAt_unique {z : Center P} {d : Dir} {xs : List (Seg P)} {k k' : Nat}
    (h : z.thirdAt d xs k = true) (h' : z.thirdAt d xs k' = true) : k = k' := by
  unfold Center.thirdAt at h h'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h h'
  rw [h.2] at h'
  exact Option.some.inj h'.2

theorem thirdAt_iff (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by
  have hstop := stop_ge_three z
  constructor
  · intro h
    refine ⟨thirdAt_imp_start_add_three_le h, thirdAt_imp_thirdShapeAt h, ?_⟩
    rcases thirdShapeAt_position (thirdAt_imp_thirdShapeAt h) with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ⟨h2, thirdAt_imp_first h (z.stop - 1) (by omega)⟩
  · rintro ⟨hge, hsh, hpos⟩
    unfold Center.thirdAt Center.firstShapeIndex?
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hge, ?_⟩
    rcases hpos with h1 | ⟨rfl, hprev⟩
    · have hk : k = z.stop - 1 := by omega
      subst hk
      simp [hsh]
    · simp [hprev, hsh]

theorem thirdShapeAt_unique_of_alternating (s : AltSeq P) {z : Center P} {d : Dir} {k k' : Nat}
    (h : z.thirdShapeAt d s.items k = true) (h' : z.thirdShapeAt d s.items k' = true) : k = k' := by
  have hstop := stop_ge_three z
  have hnot_both : ∀ (h1 : z.thirdShapeAt d s.items (z.stop - 1) = true)
      (h2 : z.thirdShapeAt d s.items z.stop = true), False := by
    intro h1 h2
    have hsucc : z.stop - 1 + 1 = z.stop := by omega
    cases d with
    | up =>
      obtain ⟨_, _, b1, _, hb1, _, _, hdb1, _⟩ := (thirdShapeAt_up_iff z s.items (z.stop - 1)).mp h1
      obtain ⟨_, _, b2, _, hb2, _, _, hdb2, _⟩ := (thirdShapeAt_up_iff z s.items z.stop).mp h2
      rw [hsucc] at hb1
      have hadj := Chan.Proofs.AltBasics.altSeq_adjacent_dir s hb1 hb2
      rw [hdb1, hdb2] at hadj
      cases hadj
    | down =>
      obtain ⟨_, _, b1, _, hb1, _, _, hdb1, _⟩ := (thirdShapeAt_down_iff z s.items (z.stop - 1)).mp h1
      obtain ⟨_, _, b2, _, hb2, _, _, hdb2, _⟩ := (thirdShapeAt_down_iff z s.items z.stop).mp h2
      rw [hsucc] at hb1
      have hadj := Chan.Proofs.AltBasics.altSeq_adjacent_dir s hb1 hb2
      rw [hdb1, hdb2] at hadj
      cases hadj
  rcases thirdShapeAt_position h with h1 | h1 <;> rcases thirdShapeAt_position h' with h2 | h2
  · omega
  · exfalso
    have hk : k = z.stop - 1 := by omega
    rw [hk] at h
    rw [h2] at h'
    exact hnot_both h h'
  · exfalso
    have hk' : k' = z.stop - 1 := by omega
    rw [h1] at h
    rw [hk'] at h'
    exact hnot_both h' h
  · omega

theorem thirdAt_iff_of_alternating (s : AltSeq P) (z : Center P) (d : Dir) (k : Nat) :
    z.thirdAt d s.items k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d s.items k = true := by
  have hstop := stop_ge_three z
  rw [thirdAt_iff]
  constructor
  · rintro ⟨hge, hsh, _⟩
    exact ⟨hge, hsh⟩
  · rintro ⟨hge, hsh⟩
    refine ⟨hge, hsh, ?_⟩
    rcases thirdShapeAt_position hsh with h1 | rfl
    · exact Or.inl h1
    · refine Or.inr ⟨rfl, ?_⟩
      cases hprev : z.thirdShapeAt d s.items (z.stop - 1) with
      | false => rfl
      | true =>
        have heq := thirdShapeAt_unique_of_alternating s hprev hsh
        omega

theorem thirdAt_last_cover_imp_more_ne_nil {z : Center P} {d : Dir} {xs : List (Seg P)}
    (h : z.thirdAt d xs (z.stop - 1) = true) : z.more ≠ [] := by
  have hge := thirdAt_imp_start_add_three_le h
  intro hnil
  simp only [Center.stop, Center.cover, hnil, List.length_cons, List.length_nil] at hge
  omega

theorem thirdAt_stop_of_shape_of_more_nil {z : Center P} {d : Dir} {xs : List (Seg P)}
    (hm : z.more = []) (h : z.thirdShapeAt d xs z.stop = true) :
    z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by
  have hstop := stop_ge_three z
  have _ := hm
  rw [thirdAt_iff]
  constructor
  · rintro ⟨_, _, hpos⟩
    rcases hpos with h1 | ⟨_, h2⟩
    · omega
    · exact h2
  · intro hprev
    exact ⟨hstop, h, Or.inr ⟨rfl, hprev⟩⟩

theorem departureIndex?_eq_some_iff (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by
  have hstop := stop_ge_three z
  unfold Center.departureIndex?
  constructor
  · intro h
    exact List.find?_some h
  · intro h
    rcases thirdShapeAt_position (thirdAt_imp_thirdShapeAt h) with h1 | rfl
    · have hk : k = z.stop - 1 := by omega
      subst hk
      simp [h]
    · have hprev : z.thirdAt d xs (z.stop - 1) = false := by
        cases hp : z.thirdAt d xs (z.stop - 1) with
        | false => rfl
        | true =>
          have heq := thirdAt_unique hp h
          omega
      simp [hprev, h]

theorem thirdBuyAt_iff_departure (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k :=
  (departureIndex?_eq_some_iff z .up xs k).symm

theorem thirdSellAt_iff_departure (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k :=
  (departureIndex?_eq_some_iff z .down xs k).symm

theorem destroyed_iff (z : Center P) (xs : List (Seg P)) :
    z.destroyed xs = true ↔ ∃ d k, z.thirdAt d xs k = true := by
  unfold Center.destroyed
  simp only [Bool.or_eq_true, Option.isSome_iff_exists, departureIndex?_eq_some_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨.up, k, hk⟩
    · exact ⟨.down, k, hk⟩
  · rintro ⟨d, k, hk⟩
    cases d with
    | up => exact Or.inl ⟨k, hk⟩
    | down => exact Or.inr ⟨k, hk⟩

/-! ## 四、买与卖互斥 -/

theorem leavesUp_not_leavesDown (z : Center P) (s : Seg P) :
    ¬ (z.leavesUp s ∧ z.leavesDown s) := by
  rintro ⟨hup, hdn⟩
  exact Chan.Proofs.OrderIntervals.gapUp_not_gapDown hup hdn

theorem thirdBuyEvent_not_thirdSellEvent (z : Center P) (leave back : Seg P) :
    ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by
  rintro ⟨⟨_, hb, _⟩, ⟨_, hs, _⟩⟩
  rw [hb] at hs
  cases hs

theorem thirdBuyEvent_thirdSellEvent_back_disjoint (z : Center P) (l₁ l₂ back : Seg P) :
    ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by
  rintro ⟨⟨_, hb, _⟩, ⟨_, hs, _⟩⟩
  rw [hb] at hs
  cases hs

theorem thirdShapeAt_up_down_exclusive (z : Center P) (xs : List (Seg P)) (k : Nat) :
    ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by
  rintro ⟨hu, hd⟩
  obtain ⟨_, l1, b1, hl1, hb1, _, hbuy⟩ := (thirdShapeAt_up_iff z xs k).mp hu
  obtain ⟨_, l2, b2, hl2, hb2, _, hsell⟩ := (thirdShapeAt_down_iff z xs k).mp hd
  rw [hl1] at hl2
  rw [hb1] at hb2
  cases hl2
  cases hb2
  exact thirdBuyEvent_not_thirdSellEvent z l1 b1 ⟨hbuy, hsell⟩

theorem thirdAt_up_down_exclusive (z : Center P) (xs : List (Seg P)) (k k' : Nat) :
    ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by
  rintro ⟨hu, hd⟩
  obtain ⟨s1, hs1, h1⟩ := departureIndex?_up_at_stop ((departureIndex?_eq_some_iff z .up xs k).mpr hu)
  obtain ⟨s2, hs2, h2⟩ := departureIndex?_down_at_stop ((departureIndex?_eq_some_iff z .down xs k').mpr hd)
  rw [hs1] at hs2
  cases hs2
  exact leavesUp_not_leavesDown z s1 ⟨h1, h2⟩

theorem thirdBuyAt_thirdSellAt_exclusive (z : Center P) (xs : List (Seg P)) (k k' : Nat) :
    ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) :=
  thirdAt_up_down_exclusive z xs k k'

theorem departureIndex?_up_down_exclusive (z : Center P) (xs : List (Seg P)) :
    ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by
  rintro ⟨hu, hd⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp hd
  exact thirdAt_up_down_exclusive z xs k k'
    ⟨(departureIndex?_eq_some_iff z .up xs k).mp hk,
     (departureIndex?_eq_some_iff z .down xs k').mp hk'⟩

/-! ## 五、延伸判据与离开 -/

theorem not_extendsWith_iff (z : Center P) (s : Seg P) :
    ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by
  rw [Center.extendsWith, Chan.Proofs.OrderIntervals.overlaps_iff_not_gap]
  change ¬ (¬ z.leavesUp s ∧ ¬ z.leavesDown s) ↔ _
  by_cases hu : z.leavesUp s <;> by_cases hd : z.leavesDown s <;> simp [hu, hd]

theorem extends_leaves_trichotomy (z : Center P) (s : Seg P) :
    (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by
  by_cases he : z.extendsWith s
  · have hnot : ¬ (z.leavesUp s ∨ z.leavesDown s) := fun h =>
      (not_extendsWith_iff z s).mpr h he
    exact Or.inl ⟨he, fun hu => hnot (Or.inl hu), fun hd => hnot (Or.inr hd)⟩
  · rcases (not_extendsWith_iff z s).mp he with hu | hd
    · exact Or.inr (Or.inl ⟨he, hu, fun h => leavesUp_not_leavesDown z s ⟨hu, h⟩⟩)
    · exact Or.inr (Or.inr ⟨he, fun h => leavesUp_not_leavesDown z s ⟨h, hd⟩, hd⟩)

theorem extendsWith_of_touch_lo (z : Center P) (s : Seg P) (h : s.range.hi = z.core.lo) :
    z.extendsWith s :=
  (Chan.Proofs.OrderIntervals.overlaps_comm s.range z.core).mp
    (Chan.Proofs.OrderIntervals.overlaps_of_touch h)

theorem extendsWith_of_touch_hi (z : Center P) (s : Seg P) (h : s.range.lo = z.core.hi) :
    z.extendsWith s :=
  Chan.Proofs.OrderIntervals.overlaps_of_touch h.symm

theorem thirdBuyEvent_back_not_extendsWith {z : Center P} {leave back : Seg P}
    (h : z.thirdBuyEvent leave back) : ¬ z.extendsWith back :=
  (not_extendsWith_iff z back).mpr (Or.inl h.2.2)

theorem thirdSellEvent_back_not_extendsWith {z : Center P} {leave back : Seg P}
    (h : z.thirdSellEvent leave back) : ¬ z.extendsWith back :=
  (not_extendsWith_iff z back).mpr (Or.inr h.2.2)

theorem not_thirdSellEvent_of_touch (z : Center P) (leave back : Seg P)
    (h : back.range.hi = z.core.lo) : ¬ z.thirdSellEvent leave back :=
  fun hs => thirdSellEvent_back_not_extendsWith hs (extendsWith_of_touch_lo z back h)

theorem not_thirdBuyEvent_of_touch (z : Center P) (leave back : Seg P)
    (h : back.range.lo = z.core.hi) : ¬ z.thirdBuyEvent leave back :=
  fun hb => thirdBuyEvent_back_not_extendsWith hb (extendsWith_of_touch_hi z back h)

theorem window?_succ_isSome_iff {xs : List (Seg P)} {i j : Nat} {z : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) :
    (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields h
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hs).1
  have hex : xs.extract i (j + 1) = z.a :: z.b :: z.c :: (z.more ++ [s]) := by
    rw [extract_succ_eq_append (by omega) hs, hwf.1]
    rfl
  unfold window?
  have hngt : ¬ (j + 1 > xs.length) := by omega
  simp only [hngt, ↓reduceIte, hex, z.seed, ↓reduceDIte]
  constructor
  · intro his
    split at his
    · rename_i hext
      exact hext s (by simp)
    · simp at his
  · intro hext
    have hall : ∀ t ∈ z.more ++ [s], overlaps z.core t.range := by
      intro t ht
      rcases List.mem_append.mp ht with hm | hsin
      · exact z.extension t hm
      · simp only [List.mem_singleton] at hsin
        subst hsin
        exact hext
    split
    · rfl
    · rename_i hneg
      exact False.elim (hneg hall)

theorem window?_succ_core {xs : List (Seg P)} {i j : Nat} {z z' : Center P}
    (h : window? xs i j = some z) (h' : window? xs i (j+1) = some z') : z'.core = z.core := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields h
  have hwf' := Chan.Proofs.CanonicalTower.win_fields h'
  have hjlt : j < xs.length := by omega
  have hex : xs.extract i (j + 1) = z.a :: z.b :: z.c :: (z.more ++ [xs[j]]) := by
    rw [extract_succ_eq_append (by omega) (List.getElem?_eq_getElem hjlt), hwf.1]
    rfl
  have hcov : z'.cover = z.a :: z.b :: z.c :: (z.more ++ [xs[j]]) := hwf'.1.symm.trans hex
  simp only [Center.cover, List.cons.injEq] at hcov
  obtain ⟨ha, hb, hc, _⟩ := hcov
  exact bar_ext (by simp [Center.core, ha, hb, hc]) (by simp [Center.core, ha, hb, hc])

theorem window?_succ_cover {xs : List (Seg P)} {i j : Nat} {z z' : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) (h' : window? xs i (j+1) = some z') :
    z'.cover = z.cover ++ [s] := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields h
  have hwf' := Chan.Proofs.CanonicalTower.win_fields h'
  rw [← hwf'.1, extract_succ_eq_append (by omega) hs, hwf.1]

theorem window?_stops_iff_leaves {xs : List (Seg P)} {i j : Nat} {z : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) :
    window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by
  rw [← not_extendsWith_iff, ← window?_succ_isSome_iff h hs]
  cases window? xs i (j + 1) <;> simp

theorem destroyed_imp_back_leaves {z : Center P} {xs : List (Seg P)} (h : z.destroyed xs = true) :
    ∃ (d : Dir) (k : Nat) (back : Seg P),
      z.thirdAt d xs k = true ∧
      (k + 1 = z.stop ∨ k = z.stop) ∧
      xs[k + 1]? = some back ∧
      (match d with
       | .up => z.leavesUp back
       | .down => z.leavesDown back) := by
  obtain ⟨d, k, hk⟩ := (destroyed_iff z xs).mp h
  have hsh := thirdAt_imp_thirdShapeAt hk
  have hpos := thirdShapeAt_position hsh
  cases d with
  | up =>
    obtain ⟨_, _, back, _, hback, _, _, _, hlv⟩ := (thirdShapeAt_up_iff z xs k).mp hsh
    exact ⟨.up, k, back, hk, hpos, hback, hlv⟩
  | down =>
    obtain ⟨_, _, back, _, hback, _, _, _, hlv⟩ := (thirdShapeAt_down_iff z xs k).mp hsh
    exact ⟨.down, k, back, hk, hpos, hback, hlv⟩

theorem canSeedCenter_iff_window3 (xs : List (Seg P)) (i : Nat) :
    CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by
  constructor
  · intro h
    unfold CanSeedCenter at h
    cases ha : xs[i]? with
    | none => simp [ha] at h
    | some a =>
      cases hb : xs[i + 1]? with
      | none => simp [ha, hb] at h
      | some b =>
        cases hc : xs[i + 2]? with
        | none => simp [ha, hb, hc] at h
        | some c =>
          simp only [ha, hb, hc, decide_eq_true_eq] at h
          have hi2 : i + 2 < xs.length := (List.getElem?_eq_some_iff.mp hc).1
          have hngt : ¬ (i + 3 > xs.length) := by omega
          unfold window?
          simp only [hngt, ↓reduceIte, extract_three_eq ha hb hc, h, ↓reduceDIte]
          have hnil : ∀ s ∈ ([] : List (Seg P)), overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ s.range := by
            intro _ hs
            cases hs
          rw [dite_eq_left hnil]
          rfl
  · exact canSeedCenter_of_window3

/-! ## 六、换价与对偶等变（主干缺的几项） -/

theorem zone_mapEmb (f : OrderEmb P Q) (z : Center P) :
    (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by
  apply coreHull_ext
  · dsimp only [coreHullMapEmb]
    rw [zone_core, zone_core, centerMapEmb_core]
  · dsimp only [coreHullMapEmb]
    rw [zone_hull_eq, zone_hull_eq, centerMapEmb_core, centerMapEmb_cover]
    simpa [List.map_map, Function.comp_def, Seg.mapEmb] using
      mapBarEmb_hullInterval f z.core (z.cover.map (·.range))

theorem zone_dual (z : Center P) : z.dual.zone = dualCoreHull z.zone := by
  apply coreHull_ext
  · dsimp only [dualCoreHull]
    rw [zone_core, zone_core, dual_core]
  · dsimp only [dualCoreHull]
    rw [zone_hull_eq, zone_hull_eq, dual_core, dual_cover]
    simpa [List.map_map, Function.comp_def, dualSeg] using
      dualBar_hullInterval z.core (z.cover.map (·.range))

theorem extendsWith_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by
  simp only [Center.extendsWith, centerMapEmb_core, Seg.mapEmb]
  exact mapBarEmb_overlaps f z.core s.range

theorem leavesUp_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by
  simp only [Center.leavesUp, strictAbove, centerMapEmb_core, Seg.mapEmb, mapBarEmb, emb_lt_iff]

theorem leavesDown_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by
  simp only [Center.leavesDown, strictBelow, centerMapEmb_core, Seg.mapEmb, mapBarEmb, emb_lt_iff]

theorem thirdBuyEvent_mapEmb (f : OrderEmb P Q) (z : Center P) (leave back : Seg P) :
    (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by
  simp only [Center.thirdBuyEvent, Center.leavesUp, strictAbove, centerMapEmb_core, Seg.mapEmb,
    mapBarEmb, emb_lt_iff]

theorem thirdSellEvent_mapEmb (f : OrderEmb P Q) (z : Center P) (leave back : Seg P) :
    (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by
  simp only [Center.thirdSellEvent, Center.leavesDown, strictBelow, centerMapEmb_core, Seg.mapEmb,
    mapBarEmb, emb_lt_iff]

theorem destroyed_mapEmb (f : OrderEmb P Q) (z : Center P) (xs : List (Seg P)) :
    (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by
  unfold Center.destroyed
  rw [departureIndex?_mapEmb, departureIndex?_mapEmb]

theorem extendsWith_dual (z : Center P) (s : Seg P) :
    z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by
  simp only [Center.extendsWith, dual_core, dualSeg]
  exact dualBar_overlaps z.core s.range

theorem leavesUp_dual (z : Center P) (s : Seg P) :
    z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by
  simp only [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow, dual_core, dualSeg,
    dualBar, OrderDual.toDual_lt_toDual]

theorem leavesDown_dual (z : Center P) (s : Seg P) :
    z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by
  simp only [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow, dual_core, dualSeg,
    dualBar, OrderDual.toDual_lt_toDual]

theorem thirdBuyEvent_dual (z : Center P) (leave back : Seg P) :
    z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by
  have hdir : back.dir.flip = .down ↔ back.dir = .up := by
    cases back.dir <;> decide
  simp only [Center.thirdBuyEvent, Center.thirdSellEvent, Center.leavesUp, Center.leavesDown,
    strictAbove, strictBelow, dual_core, dualSeg, dualBar, OrderDual.toDual_lt_toDual, hdir]

theorem thirdSellEvent_dual (z : Center P) (leave back : Seg P) :
    z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by
  have hdir : back.dir.flip = .up ↔ back.dir = .down := by
    cases back.dir <;> decide
  simp only [Center.thirdBuyEvent, Center.thirdSellEvent, Center.leavesUp, Center.leavesDown,
    strictAbove, strictBelow, dual_core, dualSeg, dualBar, OrderDual.toDual_lt_toDual, hdir]

theorem thirdBuyAt_dual (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k :=
  thirdAt_dual z .up xs k

theorem thirdSellAt_dual (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k :=
  thirdAt_dual z .down xs k

theorem destroyed_dual (z : Center P) (xs : List (Seg P)) :
    z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by
  unfold Center.destroyed
  rw [departureIndex?_dual, departureIndex?_dual]
  exact Bool.or_comm _ _

end

end Chan.Proofs.CenterBasics
