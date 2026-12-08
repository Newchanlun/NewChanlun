module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CutChainBasics

/-!
# 级别塔基础性质

本模块收关于级别塔已实现层、合法塔、重起运行、切点存在读数、嵌套切点族与空塔的若干定理。
各条的前提与结论见各自的陈述。
-/

namespace Chan.Proofs.LevelTowerBasics

open Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-- 规则深度平移的评分一致谓词：对任意线序价格载体、局部深度 j、段列、历史与起止下标，
重起规则 restart 在深度 j 的 rank 与原规则 r 在深度 k + j 的 rank 相等（不约束 confirmed 标志）。 -/
def DepthShiftRank (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat), restart.rank j xs past i stop = r.rank (k+j) xs past i stop

/-- 规则深度平移的评分与确认标志一致谓词：对任意线序价格载体、局部深度 j、段列、历史与起止下标，
重起规则 restart 在深度 j 的 rank 与 confirmed 标志均与原规则 r 在深度 k + j 的对应值相等。 -/
def DepthShiftAgreement (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat),
    restart.rank j xs past i stop = r.rank (k+j) xs past i stop ∧
    restart.confirmed j xs past i stop = r.confirmed (k+j) xs past i stop

/-- 在当前快照的第 k 个切点行读取原始切点 j 是否存在；该行不存在时返回假。 -/
def cutPresent {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    (k j : Nat) (h : List P) : Bool :=
  ((snap h).cuts[k]?).any (fun row => row.contains j)

end

private theorem cutPresent_mono {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true) :
    cutPresent snap lo j h = true := by
  unfold cutPresent at hpos ⊢
  simp only [LevelTower.cuts, List.getElem?_map] at hpos ⊢
  cases hhi : (snap h).partition.rows[hi]? with
  | none => simp [hhi] at hpos
  | some high =>
    rw [hhi] at hpos
    simp only [Option.map_some, Option.any_some, List.contains_eq_mem, decide_eq_true_eq] at hpos
    have hhi_lt : hi < (snap h).partition.rows.length := (List.getElem?_eq_some_iff.mp hhi).1
    have hlo_lt : lo < (snap h).partition.rows.length := Nat.lt_of_le_of_lt hle hhi_lt
    have hlo : (snap h).partition.rows[lo]? = some (snap h).partition.rows[lo] :=
      List.getElem?_eq_getElem hlo_lt
    have hsub := nested_trans (snap h).partition hle hlo hhi
    rw [hlo]
    simp only [Option.map_some, Option.any_some, List.contains_eq_mem, decide_eq_true_eq]
    exact hsub j hpos

private theorem mem_zip_tail_iff_getElem {α : Type*} {l : List α} {x : α × α} :
    x ∈ l.zip l.tail ↔
      ∃ (m : Nat) (hm : m + 1 < l.length), x = (l[m]'(by omega), l[m + 1]'hm) := by
  constructor
  · intro hx
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hx
    have hml : m + 1 < l.length := by
      simp only [List.length_zip, List.length_tail] at hm
      omega
    refine ⟨m, hml, ?_⟩
    rw [← hget]
    simp [List.getElem_zip, List.getElem_tail]
  · rintro ⟨m, hm, rfl⟩
    have hzm : m < (l.zip l.tail).length := by
      simp only [List.length_zip, List.length_tail]
      omega
    have hget : (l.zip l.tail)[m]'hzm = (l[m]'(by omega), l[m + 1]'hm) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hget]
    exact List.getElem_mem hzm

private theorem getElem_le_of_pairwise_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (hab : a ≤ b) :
    l[a]'ha ≤ l[b]'hb := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hp) a b ha hb hlt)

private theorem idx_lt_of_getElem_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (hlt : l[a]'ha < l[b]'hb) :
    a < b := by
  by_contra hnot
  have hle : l[b]'hb ≤ l[a]'ha := getElem_le_of_pairwise_lt hp hb ha (Nat.le_of_not_lt hnot)
  omega

private theorem idx_eq_of_getElem_eq {l : List Nat} (hp : l.Pairwise (· < ·))
    {a b : Nat} (ha : a < l.length) (hb : b < l.length) (heq : l[a]'ha = l[b]'hb) :
    a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h2 | h3
  · have := (List.pairwise_iff_getElem.mp hp) a b ha hb h1; omega
  · exact h2
  · have := (List.pairwise_iff_getElem.mp hp) b a hb ha h3; omega

private theorem idxOf_range_eq {n k : Nat} (hk : k < n) : (List.range n).idxOf k = k := by
  have hget : (List.range n)[k]'(by simp [hk]) = k := List.getElem_range (by simp [hk])
  have hnodup : (List.range n).Nodup := List.nodup_range
  simpa [hget] using List.Nodup.idxOf_getElem hnodup k (by simp [hk])

private theorem map_idxOf_bottom_eq {base : AltSeq P} (row : CutChain base.items.length) :
    row.marks.map (Stage.bottom base).raw.idxOf = row.marks := by
  conv_rhs => rw [← List.map_id (l := row.marks)]
  apply List.map_congr_left
  intro x hx
  have hlt : x < base.items.length + 1 := Nat.lt_succ_of_le (row.bounded x hx)
  simpa [Stage.bottom] using idxOf_range_eq hlt

private theorem coarsen_exists {xs : List (Seg P)} {i j : Nat} {dir : CoarseDirPolicy}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ s : Seg P, BlockRule.coarsen xs i j dir = some s := by
  unfold BlockRule.coarsen
  simp only [hij, hj, and_self, ↓reduceIte]
  cases he : xs.extract i j with
  | nil =>
    have hlen : (xs.extract i j).length = 0 := by rw [he]; rfl
    simp [List.extract] at hlen
    omega
  | cons a tail =>
    exact ⟨_, rfl⟩

private theorem ascend_extract {s up : Stage P} {dir : CoarseDirPolicy} {row lc : List Nat}
    (h : s.ascend dir row = some (lc, up)) :
    2 ≤ row.length ∧ (∀ j ∈ row, j ∈ s.raw) ∧
      lc = row.map (fun j => s.raw.idxOf j) ∧ up.raw = row := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · rename_i hgood
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hgood
    simp only [bind, Option.bind] at h
    cases hm : ((row.map fun j => s.raw.idxOf j).zip
        (row.map fun j => s.raw.idxOf j).tail).mapM
        (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
    | none => simp [hm] at h
    | some bs =>
      rw [hm] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hlc, hup⟩ := h
      refine ⟨hgood.1, fun j hj => by simpa using List.all_eq_true.mp hgood.2 j hj,
        hlc.symm, by rw [← hup]⟩

private theorem realize_levels_spec {dir : CoarseDirPolicy} {s top : Stage P}
    {rows : List (List Nat)} {levels : List (Stage P × List Nat)}
    (hreal : realize dir s rows = some (levels, top)) :
    ∃ hlen : levels.length = rows.length,
      (∀ (k : Nat) (hk : k < rows.length),
        let st := (levels[k]'(by omega)).1
        let lc := (levels[k]'(by omega)).2
        lc = (rows[k]'hk).map (fun j => st.raw.idxOf j) ∧
        (∀ j ∈ rows[k]'hk, j ∈ st.raw)) ∧
      (∀ (h0 : 0 < rows.length), (levels[0]'(by omega)).1 = s) ∧
      (∀ (m : Nat) (hm : m + 1 < rows.length),
        (levels[m + 1]'(by omega)).1.raw = rows[m]'(by omega)) := by
  induction rows generalizing s levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨rfl, fun k hk => by simp at hk, fun h0 => by simp at h0, fun m hm => by simp at hm⟩
  | cons row rest ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases hasc : s.ascend dir row with
    | none => simp [hasc] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [hasc] at hreal
      cases hrest : realize dir up rest with
      | none => simp [hrest] at hreal
      | some q =>
        obtain ⟨lv', top'⟩ := q
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        obtain ⟨_, hsub, hlc, hup_raw⟩ := ascend_extract hasc
        obtain ⟨hlen', hspec', h0', hraw'⟩ := ih hrest
        refine ⟨by simp [hlen'], ?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => exact ⟨hlc, hsub⟩
          | succ k' => exact hspec' k' (by simp at hk; omega)
        · intro _
          rfl
        · intro m hm
          cases m with
          | zero =>
            have h0lt : 0 < rest.length := by simp at hm; omega
            have hup0 := h0' h0lt
            simpa [hup0] using hup_raw
          | succ m' =>
            exact hraw' m' (by simp at hm; omega)

private theorem valid_local_step3 {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree r)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hreal : t.stages? = some (levels, top))
    {k : Nat} (hk : k < levels.length) {p : Nat × Nat}
    (hp : p ∈ (levels[k]'hk).2.zip (levels[k]'hk).2.tail) :
    p.1 + 3 ≤ p.2 := by
  unfold ValidDecomp at hvalid
  rw [hreal] at hvalid
  have hentry : (levels[k]'hk, k) ∈ levels.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hk])
  have hrow := List.all_eq_true.mp hvalid (levels[k]'hk, k) hentry
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp
  have hp_mem : (p, idx) ∈ ((levels[k]'hk).2.zip (levels[k]'hk).2.tail).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa [hget] using List.getElem?_eq_getElem hidx)
  have hrank := List.all_eq_true.mp hrow (p, idx) hp_mem
  cases hr : r.rank k (levels[k]'hk).1.items ((levels[k]'hk).2.take idx).reverse p.1 p.2 with
  | none => simp [hr] at hrank
  | some sc => exact hmin k (levels[k]'hk).1.items _ p.1 p.2 sc hr

private theorem filter_blocks_ge_sub {n : Nat} (low : CutChain n) {u v : Nat}
    (huv : u ≤ v) (hv : v < low.marks.length) :
    v - u ≤ ((blocksOf low).filter
      (fun c => decide (low.marks[u]'(by omega) ≤ c.1 ∧ c.2 ≤ low.marks[v]'hv))).length := by
  set L := blocksOf low
  set pred : Nat × Nat → Bool :=
    fun c => decide (low.marks[u]'(by omega) ≤ c.1 ∧ c.2 ≤ low.marks[v]'hv)
  have hLlen : L.length = low.marks.length - 1 := blocksOf_length low
  have hsplit : L = L.take u ++ ((L.drop u).take (v - u) ++ (L.drop u).drop (v - u)) := by
    rw [List.take_append_drop, List.take_append_drop]
  have hhp : low.marks.Pairwise (· < ·) := List.isChain_iff_pairwise.mp low.increasing
  have hall : ∀ c ∈ (L.drop u).take (v - u), pred c = true := by
    intro c hc
    obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hc
    have ht_lt : t < v - u := by
      simp only [List.length_take, List.length_drop, hLlen] at ht
      omega
    have hut_lt : u + t < L.length := by omega
    have hc_eq : c = L[u + t]'hut_lt := by
      rw [← hget]
      simp [List.getElem_take, List.getElem_drop]
    have hLget : L[u + t]'hut_lt =
        (low.marks[u + t]'(by omega), low.marks[u + t + 1]'(by omega)) := by
      simp [L, blocksOf, List.getElem_zip, List.getElem_tail]
    rw [hc_eq, hLget]
    simp only [pred, decide_eq_true_eq]
    exact ⟨getElem_le_of_pairwise_lt hhp (by omega) (by omega) (by omega),
           getElem_le_of_pairwise_lt hhp (by omega) hv (by omega)⟩
  have hflt_eq : ((L.drop u).take (v - u)).filter pred = (L.drop u).take (v - u) :=
    List.filter_eq_self.mpr hall
  have hmid_len : ((L.drop u).take (v - u)).length = v - u := by
    simp only [List.length_take, List.length_drop, hLlen]
    omega
  conv_rhs => rw [hsplit]
  simp only [List.filter_append, List.length_append, hflt_eq, hmid_len]
  omega

private theorem ends_eq_of_depthShiftRank {r restart : BlockRule.{u}} {k : Nat}
    (hshift : DepthShiftRank r restart k) (j : Nat) (xs : List (Seg P)) (past : List Nat)
    (i : Nat) :
    restart.ends j xs past i = r.ends (k + j) xs past i := by
  unfold BlockRule.ends
  congr 1
  funext stop
  simp only [hshift j xs past i stop]

private theorem preferred_eq_of_depthShiftRank {r restart : BlockRule.{u}} {k : Nat}
    (hshift : DepthShiftRank r restart k) (j : Nat) (xs : List (Seg P)) (past : List Nat)
    (i stop : Nat) :
    restart.preferred j xs past i stop = r.preferred (k + j) xs past i stop := by
  unfold BlockRule.preferred
  rw [hshift j xs past i stop, ends_eq_of_depthShiftRank hshift j xs past i]

private theorem deterministicBlocks_eq_of_depthShiftRank {r restart : BlockRule.{u}} {k : Nat}
    (hshift : DepthShiftRank r restart k) (j : Nat) (xs : List (Seg P)) (marks : List Nat) :
    DeterministicBlocks restart j xs marks = DeterministicBlocks r (k + j) xs marks := by
  unfold DeterministicBlocks
  congr 1
  congr 1
  funext p
  simp only [ends_eq_of_depthShiftRank hshift j xs _ p.1,
    preferred_eq_of_depthShiftRank hshift j xs _ p.1]

private theorem run_drop_of_realize_take {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {k d : Nat} {s0 st : Stage P} {cs : List (List Nat)} {lower : List (Stage P × List Nat)}
    (hrun : Run r dir d s0 cs)
    (hprefix : realize dir s0 (cs.take k) = some (lower, st))
    (hk : k ≤ cs.length) :
    Run r dir (d + k) st (cs.drop k) := by
  induction k generalizing d s0 cs lower with
  | zero =>
    simp [realize] at hprefix
    obtain ⟨_, rfl⟩ := hprefix
    simpa using hrun
  | succ k ih =>
    cases cs with
    | nil => simp at hk
    | cons row rest =>
      cases hrun with
      | @next _ _ _ _ lc up hasc _ htail =>
        simp only [List.take_succ_cons, realize, hasc, bind, Option.bind] at hprefix
        cases hr : realize dir up (rest.take k) with
        | none => simp [hr] at hprefix
        | some q =>
          obtain ⟨lower', st'⟩ := q
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at hprefix
          obtain ⟨_, rfl⟩ := hprefix
          have hk' : k ≤ rest.length := by simp at hk; omega
          have hres := ih htail hr hk'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private theorem run_shift_of_depthShiftRank {r restart : BlockRule.{u}} {dir : CoarseDirPolicy}
    {k : Nat} (hshift : DepthShiftRank r restart k) {j : Nat} {s : Stage P}
    {rs : List (List Nat)} (hrun : Run r dir (k + j) s rs) :
    Run restart dir j s rs := by
  induction rs generalizing j s with
  | nil =>
    cases hrun with
    | top he =>
      exact .top (by rw [ends_eq_of_depthShiftRank hshift]; exact he)
  | cons row rest ih =>
    cases hrun with
    | next hasc hdet htail =>
      rename_i lc up
      have hdet' : DeterministicBlocks restart j s.items lc = true := by
        rw [deterministicBlocks_eq_of_depthShiftRank hshift]; exact hdet
      have htail' : Run restart dir (j + 1) up rest :=
        ih (by simpa [Nat.add_assoc] using htail)
      exact .next hasc hdet' htail'

private theorem bar_ext {a b : Chan.Defs.Order.Bar P}
    (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all

private theorem seg_ext {a b : Seg P}
    (hd : a.dir = b.dir) (hr : a.range = b.range) (hs : a.source = b.source)
    (hen : a.entry = b.entry) (hex : a.exit = b.exit) : a = b := by
  cases a; cases b; simp_all

private def barJoin (x b : Chan.Defs.Order.Bar P) : Chan.Defs.Order.Bar P :=
  ⟨min x.lo b.lo, max x.hi b.hi,
    le_trans (min_le_left _ _) (le_trans x.ordered (le_max_left _ _))⟩

private theorem barJoin_assoc (a b c : Chan.Defs.Order.Bar P) :
    barJoin (barJoin a b) c = barJoin a (barJoin b c) := by
  apply bar_ext <;> simp [barJoin, min_assoc, max_assoc]

private theorem foldl_barJoin_assoc (bs : List (Chan.Defs.Order.Bar P))
    (x y : Chan.Defs.Order.Bar P) :
    bs.foldl barJoin (barJoin x y) = barJoin x (bs.foldl barJoin y) := by
  induction bs generalizing y with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, barJoin_assoc]
    exact ih (barJoin y b)

private theorem hullInterval_append (a : Chan.Defs.Order.Bar P)
    (bs : List (Chan.Defs.Order.Bar P)) (c : Chan.Defs.Order.Bar P)
    (ds : List (Chan.Defs.Order.Bar P)) :
    Chan.Defs.Order.hullInterval a (bs ++ c :: ds) =
      barJoin (Chan.Defs.Order.hullInterval a bs) (Chan.Defs.Order.hullInterval c ds) := by
  change (bs ++ c :: ds).foldl barJoin a = barJoin (bs.foldl barJoin a) (ds.foldl barJoin c)
  rw [List.foldl_append, List.foldl_cons]
  exact foldl_barJoin_assoc ds (bs.foldl barJoin a) c

private theorem spanJoin_assoc (a b c : Span) :
    (a.join b).join c = a.join (b.join c) := by
  cases a; cases b; cases c
  simp [Span.join, Nat.min_assoc, Nat.max_assoc]

private theorem foldl_spanJoin_assoc (ys : List (Seg P)) (x y : Span) :
    ys.foldl (fun sp s => sp.join s.source) (x.join y) =
      x.join (ys.foldl (fun sp s => sp.join s.source) y) := by
  induction ys generalizing y with
  | nil => rfl
  | cons s ys ih =>
    simp only [List.foldl_cons, spanJoin_assoc]
    exact ih (y.join s.source)

private theorem foldl_spanJoin_append (a : Span) (bs : List (Seg P))
    (c : Seg P) (ds : List (Seg P)) :
    (bs ++ c :: ds).foldl (fun sp s => sp.join s.source) a =
      (bs.foldl (fun sp s => sp.join s.source) a).join
        (ds.foldl (fun sp s => sp.join s.source) c.source) := by
  rw [List.foldl_append, List.foldl_cons]
  exact foldl_spanJoin_assoc ds (bs.foldl (fun sp s => sp.join s.source) a) c.source

private def coarsenNonempty (a : Seg P) (tail : List (Seg P)) : Seg P :=
  ⟨CoarseDirPolicy.firstSegment.dirOf a,
    Chan.Defs.Order.hullInterval a.range (tail.map Seg.range),
    tail.foldl (fun source s => source.join s.source) a.source,
    a.entry, ((a :: tail).getLast (List.cons_ne_nil a tail)).exit,
    (coarsen_ends_inside a tail).1, (coarsen_ends_inside a tail).2⟩

private theorem coarsen_eq_coarsenNonempty {xs : List (Seg P)} {i j : Nat}
    {a : Seg P} {tail : List (Seg P)}
    (hij : i < j) (hj : j ≤ xs.length) (hex : xs.extract i j = a :: tail) :
    BlockRule.coarsen xs i j .firstSegment = some (coarsenNonempty a tail) := by
  unfold BlockRule.coarsen
  simp only [hij, hj, and_self, ↓reduceIte, hex]
  rfl

private theorem coarsenNonempty_merge (a : Seg P) (bs : List (Seg P))
    (c : Seg P) (ds : List (Seg P)) :
    coarsenNonempty (coarsenNonempty a bs) [coarsenNonempty c ds] =
      coarsenNonempty a (bs ++ c :: ds) := by
  apply seg_ext
  · rfl
  · simp only [coarsenNonempty, List.map_cons, List.map_nil, List.map_append]
    exact (hullInterval_append a.range (bs.map Seg.range) c.range (ds.map Seg.range)).symm
  · simp only [coarsenNonempty, List.foldl_cons, List.foldl_nil]
    exact (foldl_spanJoin_append a.source bs c ds).symm
  · rfl
  · simp only [coarsenNonempty, List.getLast_cons_cons, List.getLast_singleton]
    have hne : c :: ds ≠ [] := List.cons_ne_nil c ds
    have hlast : (a :: (bs ++ c :: ds)).getLast (List.cons_ne_nil _ _) =
        (c :: ds).getLast hne := by
      have hcons : a :: (bs ++ c :: ds) = (a :: bs) ++ (c :: ds) := rfl
      rw [List.getLast_congr (List.cons_ne_nil _ _) (by simp) hcons]
      exact List.getLast_append_of_ne_nil _ hne
    rw [hlast]

private theorem extract_singleton_eq {α : Type*} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.extract k (k + 1) = [xs[k]'hk] := by
  simp only [List.extract, Nat.add_sub_cancel_left]
  cases hdrop : xs.drop k with
  | nil =>
    have hlen : (xs.drop k).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen
    omega
  | cons a t =>
    simp only [List.take_succ_cons, List.take_zero]
    have h0 : (xs.drop k)[0]'(by rw [hdrop]; simp) = a := by simp [hdrop]
    simp only [List.getElem_drop, Nat.add_zero] at h0
    rw [h0]

private theorem extract_append_extract {α : Type*} (xs : List α) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    xs.extract a b ++ xs.extract b c = xs.extract a c := by
  simp only [List.extract]
  have hsum : (b - a) + (c - b) = c - a := by omega
  rw [← hsum, List.take_add, List.drop_drop]
  have hadd : a + (b - a) = b := by omega
  rw [hadd]

private theorem coarsen_singleton {xs : List (Seg P)} {k : Nat} (hk : k < xs.length) :
    BlockRule.coarsen xs k (k + 1) .firstSegment = some (xs[k]'hk) := by
  rw [coarsen_eq_coarsenNonempty (by omega) (by omega) (extract_singleton_eq xs hk)]
  rfl

private theorem coarsen_concat {xs : List (Seg P)} {a b c : Nat} {s1 s2 : Seg P}
    (hab : a < b) (hbc : b < c) (hc : c ≤ xs.length)
    (h1 : BlockRule.coarsen xs a b .firstSegment = some s1)
    (h2 : BlockRule.coarsen xs b c .firstSegment = some s2) :
    BlockRule.coarsen xs a c .firstSegment = some (coarsenNonempty s1 [s2]) := by
  cases hex1 : xs.extract a b with
  | nil =>
    unfold BlockRule.coarsen at h1
    simp [hab, (by omega : b ≤ xs.length), hex1] at h1
  | cons u us =>
    cases hex2 : xs.extract b c with
    | nil =>
      unfold BlockRule.coarsen at h2
      simp [hbc, hc, hex2] at h2
    | cons v vs =>
      have hs1 : s1 = coarsenNonempty u us := by
        have h1' := coarsen_eq_coarsenNonempty hab (by omega) hex1
        rw [h1] at h1'
        exact Option.some.inj h1'
      have hs2 : s2 = coarsenNonempty v vs := by
        have h2' := coarsen_eq_coarsenNonempty hbc hc hex2
        rw [h2] at h2'
        exact Option.some.inj h2'
      have hex12 : xs.extract a c = u :: (us ++ v :: vs) := by
        rw [← extract_append_extract xs (Nat.le_of_lt hab) (Nat.le_of_lt hbc), hex1, hex2]
        rfl
      rw [coarsen_eq_coarsenNonempty (Nat.lt_trans hab hbc) hc hex12, hs1, hs2,
        coarsenNonempty_merge]

private def StageDirectCoarsen (base : AltSeq P) (st : Stage P) : Prop :=
  ∃ hlen : st.raw.length = st.items.length + 1,
    st.raw.Pairwise (· < ·) ∧
    (∀ r ∈ st.raw, r ≤ base.items.length) ∧
    ∀ (k : Nat) (hk : k < st.items.length),
      BlockRule.coarsen base.items (st.raw[k]'(by omega)) (st.raw[k + 1]'(by omega)) .firstSegment =
        some (st.items[k]'hk)

private theorem stage_direct_coarsen_range {base : AltSeq P} {st : Stage P}
    (hdc : StageDirectCoarsen base st) {p q : Nat} (hpq : p < q) (hq : q ≤ st.items.length) :
    BlockRule.coarsen st.items p q .firstSegment =
      BlockRule.coarsen base.items
        (st.raw[p]'(by obtain ⟨hlen, _⟩ := hdc; omega))
        (st.raw[q]'(by obtain ⟨hlen, _⟩ := hdc; omega)) .firstSegment := by
  obtain ⟨hlen, hpw, hbnd, hblk⟩ := hdc
  obtain ⟨m, rfl⟩ : ∃ m, q = p + 1 + m := ⟨q - p - 1, by omega⟩
  induction m with
  | zero =>
    have hp_lt : p < st.items.length := by omega
    simpa [Nat.add_zero] using (coarsen_singleton hp_lt).trans (hblk p hp_lt).symm
  | succ m ih =>
    have hmid_lt : p + 1 + m < st.items.length := by omega
    have hleft_ex := coarsen_exists (xs := st.items) (dir := .firstSegment)
      (by omega : p < p + 1 + m) (by omega)
    obtain ⟨u1, hu1⟩ := hleft_ex
    have hu1_base : BlockRule.coarsen base.items (st.raw[p]'(by omega))
        (st.raw[p + 1 + m]'(by omega)) .firstSegment = some u1 :=
      (ih (by omega) (by omega)).symm.trans hu1
    have hu2_st : BlockRule.coarsen st.items (p + 1 + m) (p + 1 + m + 1) .firstSegment =
        some (st.items[p + 1 + m]'hmid_lt) :=
      coarsen_singleton hmid_lt
    have hu2_base : BlockRule.coarsen base.items (st.raw[p + 1 + m]'(by omega))
        (st.raw[p + 1 + m + 1]'(by omega)) .firstSegment =
        some (st.items[p + 1 + m]'hmid_lt) :=
      hblk (p + 1 + m) hmid_lt
    have hst_cat := coarsen_concat (by omega : p < p + 1 + m)
      (by omega : p + 1 + m < p + 1 + (m + 1)) hq hu1 hu2_st
    have hr_lt1 : st.raw[p]'(by omega) < st.raw[p + 1 + m]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) p (p + 1 + m) (by omega) (by omega) (by omega)
    have hr_lt2 : st.raw[p + 1 + m]'(by omega) < st.raw[p + 1 + (m + 1)]'(by omega) :=
      (List.pairwise_iff_getElem.mp hpw) (p + 1 + m) (p + 1 + (m + 1))
        (by omega) (by omega) (by omega)
    have hr_le : st.raw[p + 1 + (m + 1)]'(by omega) ≤ base.items.length :=
      hbnd _ (List.getElem_mem (by omega))
    have hbase_cat := coarsen_concat hr_lt1 hr_lt2 hr_le hu1_base hu2_base
    exact hst_cat.trans hbase_cat.symm

private theorem mapM_coarsen_spec {xs ys : List (Seg P)} {pairs : List (Nat × Nat)}
    (hm : pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    ∃ hlen : ys.length = pairs.length,
      ∀ (k : Nat) (hk : k < pairs.length),
        BlockRule.coarsen xs (pairs[k]'hk).1 (pairs[k]'hk).2 .firstSegment =
          some (ys[k]'(by omega)) := by
  induction pairs generalizing ys with
  | nil =>
    simp at hm
    subst ys
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : BlockRule.coarsen xs p.1 p.2 .firstSegment with
    | none => simp [hc] at hm
    | some u =>
      rw [hc] at hm
      cases hrest : ps.mapM (fun q => BlockRule.coarsen xs q.1 q.2 .firstSegment) with
      | none => simp [hrest] at hm
      | some us =>
        rw [hrest] at hm
        simp only [pure, Option.some.injEq] at hm
        subst ys
        obtain ⟨hlen, hget⟩ := ih hrest
        refine ⟨by simp [hlen], ?_⟩
        intro k hk
        cases k with
        | zero => exact hc
        | succ k' => exact hget k' (by simp at hk; omega)

private theorem coarsen_bounds {xs : List (Seg P)} {i j : Nat} {s : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some s) :
    i < j ∧ j ≤ xs.length := by
  unfold BlockRule.coarsen at hc
  split at hc
  · assumption
  · contradiction

private theorem stage_bottom_direct_coarsen (base : AltSeq P) :
    StageDirectCoarsen base (Stage.bottom base) := by
  refine ⟨by simp [Stage.bottom], by simp [Stage.bottom, List.pairwise_lt_range],
    fun r hr => by simp [Stage.bottom] at hr; omega, ?_⟩
  intro k hk
  simp only [Stage.bottom, List.getElem_range]
  exact coarsen_singleton hk

private theorem stage_ascend_direct_coarsen {base : AltSeq P} {st up : Stage P}
    {marks lc : List Nat}
    (hdc : StageDirectCoarsen base st)
    (hasc : st.ascend .firstSegment marks = some (lc, up)) :
    StageDirectCoarsen base up := by
  have ⟨hst_len, hst_pw, hst_bnd, _⟩ := hdc
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hgood
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hgood
    have hsub : ∀ m ∈ marks, m ∈ st.raw := fun m hm => by
      simpa using List.all_eq_true.mp hgood.2 m hm
    simp only [bind, Option.bind] at hasc
    set localCuts := marks.map (fun j => st.raw.idxOf j)
    cases hm : (localCuts.zip localCuts.tail).mapM
        (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨_, hup⟩ := hasc
      subst up
      obtain ⟨hylen, hyget⟩ := mapM_coarsen_spec hm
      have hlc_len : localCuts.length = marks.length := List.length_map _
      have hpair_len : (localCuts.zip localCuts.tail).length = marks.length - 1 := by
        simp [List.length_zip, List.length_tail, hlc_len]
      have hmarks_len : marks.length = ys.length + 1 := by omega
      have hlc_chain : localCuts.IsChain (· < ·) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hkp : k < (localCuts.zip localCuts.tail).length := by omega
        have hck := hyget k hkp
        have hpair_k : (localCuts.zip localCuts.tail)[k]'hkp =
            (localCuts[k]'(by omega), localCuts[k + 1]'hk) := by
          simp [List.getElem_zip, List.getElem_tail]
        rw [hpair_k] at hck
        exact (coarsen_bounds hck).1
      have hlc_pw : localCuts.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hlc_chain
      have hmarks_pw : marks.Pairwise (· < ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        have hidx_lt : st.raw.idxOf (marks[a]'ha) < st.raw.idxOf (marks[b]'hb) := by
          have h := (List.pairwise_iff_getElem.mp hlc_pw) a b (by omega) (by omega) hab
          simpa [localCuts] using h
        have ha_raw : st.raw[st.raw.idxOf (marks[a]'ha)]'(List.idxOf_lt_length_of_mem
            (hsub _ (List.getElem_mem ha))) = marks[a]'ha :=
          List.getElem_idxOf _
        have hb_raw : st.raw[st.raw.idxOf (marks[b]'hb)]'(List.idxOf_lt_length_of_mem
            (hsub _ (List.getElem_mem hb))) = marks[b]'hb :=
          List.getElem_idxOf _
        rw [← ha_raw, ← hb_raw]
        exact (List.pairwise_iff_getElem.mp hst_pw) _ _ _ _ hidx_lt
      refine ⟨hmarks_len, hmarks_pw, fun r hr => hst_bnd r (hsub r hr), ?_⟩
      intro k hk
      change k < ys.length at hk
      have hkp : k < (localCuts.zip localCuts.tail).length := by omega
      have hck := hyget k hkp
      have hpair_k : (localCuts.zip localCuts.tail)[k]'hkp =
          (localCuts[k]'(by omega), localCuts[k + 1]'(by omega)) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hpair_k] at hck
      obtain ⟨hplt, hple⟩ := coarsen_bounds hck
      have hrange := stage_direct_coarsen_range hdc hplt hple
      have hraw_k : st.raw[localCuts[k]'(by omega)]'(by omega) = marks[k]'(by omega) := by
        simp only [localCuts, List.getElem_map]
        exact List.getElem_idxOf _
      have hraw_k1 : st.raw[localCuts[k + 1]'(by omega)]'(by omega) = marks[k + 1]'(by omega) := by
        simp only [localCuts, List.getElem_map]
        exact List.getElem_idxOf _
      rw [hraw_k, hraw_k1] at hrange
      exact hrange.symm.trans hck

private theorem realize_direct_coarsen {base : AltSeq P} {st top : Stage P}
    {cuts : List (List Nat)} {levels : List (Stage P × List Nat)}
    (hdc : StageDirectCoarsen base st)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ entry ∈ levels, StageDirectCoarsen base entry.1) ∧ StageDirectCoarsen base top := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨by simp, hdc⟩
  | cons row rows ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases hasc : st.ascend .firstSegment row with
    | none => simp [hasc] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [hasc] at hreal
      cases hrest : realize .firstSegment up rows with
      | none => simp [hrest] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := stage_ascend_direct_coarsen hdc hasc
        obtain ⟨hmore, htop⟩ := ih hup hrest
        refine ⟨?_, htop⟩
        intro entry hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact hdc
        · exact hmore entry hm

private theorem realize_stages_head {dir : CoarseDirPolicy} {s top : Stage P}
    {rows : List (List Nat)} {levels : List (Stage P × List Nat)}
    (hreal : realize dir s rows = some (levels, top)) :
    (levels.map Prod.fst ++ [top])[0]? = some s := by
  cases rows with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    rfl
  | cons row rest =>
    simp only [realize, bind, Option.bind] at hreal
    cases hasc : s.ascend dir row with
    | none => simp [hasc] at hreal
    | some p =>
      simp only [hasc] at hreal
      cases hrest : realize dir p.2 rest with
      | none => simp [hrest] at hreal
      | some q =>
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        rfl

private theorem realize_stage_raw_eq_cut {dir : CoarseDirPolicy} {s top upper : Stage P}
    {rows : List (List Nat)} {levels : List (Stage P × List Nat)} {k : Nat}
    (hreal : realize dir s rows = some (levels, top))
    (hs : (levels.map Prod.fst ++ [top])[k + 1]? = some upper) :
    rows[k]? = some upper.raw := by
  induction rows generalizing s levels k with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    simp at hs
  | cons row rest ih =>
    simp only [realize, bind, Option.bind] at hreal
    cases hasc : s.ascend dir row with
    | none => simp [hasc] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [hasc] at hreal
      cases hrest : realize dir up rest with
      | none => simp [hrest] at hreal
      | some q =>
        obtain ⟨lv', top'⟩ := q
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        cases k with
        | zero =>
          have hhead := realize_stages_head hrest
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ] at hs
          rw [hhead] at hs
          obtain ⟨rfl⟩ := Option.some.inj hs
          have hraw := (ascend_extract hasc).2.2.2
          simp [hraw]
        | succ k' =>
          simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ] at hs
          exact ih hrest hs

private theorem coarsen_first_dir {xs : List (Seg P)} {l h : Nat} {s : Seg P}
    (hc : BlockRule.coarsen xs l h .firstSegment = some s) :
    ∃ hl : l < xs.length, s.dir = (xs[l]'hl).dir := by
  have ⟨hlh, hle⟩ := coarsen_bounds hc
  have hl : l < xs.length := by omega
  unfold BlockRule.coarsen at hc
  simp only [hlh, hle, and_self, ↓reduceIte] at hc
  cases hex : xs.extract l h with
  | nil => simp [hex] at hc
  | cons a tail =>
    simp only [hex, Option.some.injEq] at hc
    subst s
    have h0 : (xs.extract l h)[0]'(by rw [hex]; simp) = a := by simp [hex]
    have hget : (xs.extract l h)[0]'(by rw [hex]; simp) = xs[l]'hl := by
      simp [List.extract]
    refine ⟨hl, ?_⟩
    change a.dir = (xs[l]'hl).dir
    rw [← h0, hget]

private theorem altSeq_dir_period (base : AltSeq P) (a d : Nat) (h : a + d < base.items.length) :
    (base.items[a + d]'h).dir =
      if d % 2 = 0 then (base.items[a]'(by omega)).dir
      else (base.items[a]'(by omega)).dir.flip := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega)
    have hch := List.isChain_iff_getElem.mp base.alternating (a + d) (by omega)
    have hstep : (base.items[a + d]'(by omega)).dir ≠ (base.items[a + (d + 1)]'h).dir := by
      simpa [Nat.add_assoc] using hch
    rw [hprev] at hstep
    by_cases heven : d % 2 = 0
    · have hodd : (d + 1) % 2 ≠ 0 := by omega
      simp only [heven, ↓reduceIte] at hstep
      simp only [hodd, ↓reduceIte]
      cases h1 : (base.items[a]'(by omega)).dir <;> cases h2 : (base.items[a + (d + 1)]'h).dir <;>
        simp_all [Dir.flip]
    · have hnext : (d + 1) % 2 = 0 := by omega
      simp only [heven, ↓reduceIte] at hstep
      simp only [hnext, ↓reduceIte]
      cases h1 : (base.items[a]'(by omega)).dir <;> cases h2 : (base.items[a + (d + 1)]'h).dir <;>
        simp_all [Dir.flip]

private theorem mem_dropLast_zip_tail_iff {α : Type*} {l : List α} {x : α × α} :
    x ∈ (l.zip l.tail).dropLast ↔
      ∃ (i : Nat) (hi : i + 2 < l.length), x = (l[i]'(by omega), l[i + 1]'(by omega)) := by
  constructor
  · intro hx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
    have hil : i + 2 < l.length := by
      simp only [List.length_dropLast, List.length_zip, List.length_tail] at hi
      omega
    refine ⟨i, hil, ?_⟩
    rw [← hget]
    simp [List.getElem_dropLast, List.getElem_zip, List.getElem_tail]
  · rintro ⟨i, hi, rfl⟩
    have hid : i < (l.zip l.tail).dropLast.length := by
      simp only [List.length_dropLast, List.length_zip, List.length_tail]
      omega
    have hget : (l.zip l.tail).dropLast[i]'hid = (l[i]'(by omega), l[i + 1]'(by omega)) := by
      simp [List.getElem_dropLast, List.getElem_zip, List.getElem_tail]
    rw [← hget]
    exact List.getElem_mem hid

public section

/-- 在首段方向策略 .firstSegment 下，对塔 t 已实现出的正深度层 upper（层号 k + 1，对应切点行 t.cuts[k]? = some row），
其段列相邻块方向交替（dir 互异），当且仅当该行每个非末块覆盖奇数个底层段（(block.2 - block.1) % 2 = 1）。 -/
theorem realized_stage_alternates_iff_odd_nonlast
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top upper : Stage P}
    {k : Nat} {row : List Nat}
    (hreal : t.stages? = some (levels, top))
    (hstage : (levels.map Prod.fst ++ [top])[k+1]? = some upper)
    (hrow : t.cuts[k]? = some row) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ block ∈ (row.zip row.tail).dropLast, (block.2 - block.1) % 2 = 1 := by
  have hcut : t.cuts[k]? = some upper.raw := realize_stage_raw_eq_cut hreal hstage
  rw [hrow] at hcut
  have hrow_eq : row = upper.raw := Option.some.inj hcut
  subst hrow_eq
  obtain ⟨hlev, htop⟩ := realize_direct_coarsen (stage_bottom_direct_coarsen base) hreal
  have hdc : StageDirectCoarsen base upper := by
    have hmem : upper ∈ levels.map Prod.fst ++ [top] := List.mem_of_getElem? hstage
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨entry, hentry, rfl⟩ | rfl
    · exact hlev entry hentry
    · exact htop
  obtain ⟨hlen, hpw, hbnd, hblk⟩ := hdc
  have hpoint : ∀ (i : Nat) (hi : i + 1 < upper.items.length),
      (upper.items[i]'(by omega)).dir ≠ (upper.items[i + 1]'hi).dir ↔
        (upper.raw[i + 1]'(by omega) - upper.raw[i]'(by omega)) % 2 = 1 := by
    intro i hi
    set r0 := upper.raw[i]'(by omega)
    set r1 := upper.raw[i + 1]'(by omega)
    obtain ⟨hl0, hd0⟩ := coarsen_first_dir (hblk i (by omega))
    obtain ⟨hl1, hd1⟩ := coarsen_first_dir (hblk (i + 1) hi)
    have hlt : r0 < r1 :=
      (List.pairwise_iff_getElem.mp hpw) i (i + 1) (by omega) (by omega) (by omega)
    have hsum : r0 + (r1 - r0) = r1 := by omega
    have hper := altSeq_dir_period base r0 (r1 - r0) (by omega)
    have hper' : (base.items[r1]'hl1).dir =
        if (r1 - r0) % 2 = 0 then (base.items[r0]'hl0).dir
        else (base.items[r0]'hl0).dir.flip := by
      simpa [hsum] using hper
    rw [hd0, hd1]
    change (base.items[r0]'hl0).dir ≠ (base.items[r1]'hl1).dir ↔ (r1 - r0) % 2 = 1
    rw [hper']
    by_cases hodd : (r1 - r0) % 2 = 1
    · simp only [hodd, iff_true]
      cases (base.items[r0]'hl0).dir <;> decide
    · have hev : (r1 - r0) % 2 = 0 := by omega
      simp [hev]
  rw [List.isChain_iff_getElem]
  constructor
  · intro hch block hblk_mem
    obtain ⟨i, hi_raw, rfl⟩ := mem_dropLast_zip_tail_iff.mp hblk_mem
    have hi : i + 1 < upper.items.length := by omega
    exact (hpoint i hi).mp (hch i hi)
  · intro hall i hi
    have hi_raw : i + 2 < upper.raw.length := by omega
    have hmem : (upper.raw[i]'(by omega), upper.raw[i + 1]'(by omega)) ∈
        (upper.raw.zip upper.raw.tail).dropLast :=
      mem_dropLast_zip_tail_iff.mpr ⟨i, hi_raw, rfl⟩
    exact (hpoint i hi).mpr (hall _ hmem)

/-- 对任意规则 r、粗化方向策略 dir 与底层交替段列 base，若塔 t 满足 ValidDecomp t = true 且 r 满足三段下界 MinThree r，
则 t.partition 满足相邻两行之间的三倍覆盖 ThreeFold，且首行（若存在）的每个块满足 b.1 + 3 ≤ b.2。 -/
theorem valid_tower_threefold_and_base_width
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree r) :
    ThreeFold t.partition ∧
      ∀ first ∈ t.partition.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2 := by
  have hreal_some : t.stages?.isSome = true := t.realized
  obtain ⟨⟨levels, top⟩, hreal⟩ := Option.isSome_iff_exists.mp hreal_some
  obtain ⟨hlen, hspec, h0_st, hraw_next⟩ := realize_levels_spec hreal
  have hcuts_len : t.cuts.length = t.partition.rows.length := by
    simp [LevelTower.cuts]
  constructor
  · intro pair hpair b hb
    obtain ⟨m, hm, hpeq⟩ := mem_zip_tail_iff_getElem.mp hpair
    have hm1_cuts : m + 1 < t.cuts.length := by omega
    have hm1_lv : m + 1 < levels.length := by omega
    have hlow_eq : pair.1 = t.partition.rows[m]'(by omega) := by rw [hpeq]
    have hhi_eq : pair.2 = t.partition.rows[m + 1]'hm := by rw [hpeq]
    obtain ⟨hlc_eq, hsub⟩ := hspec (m + 1) hm1_cuts
    have hst_raw : (levels[m + 1]'hm1_lv).1.raw = (t.partition.rows[m]'(by omega)).marks := by
      simpa [LevelTower.cuts] using hraw_next m hm1_cuts
    have hrow_hi : t.cuts[m + 1]'hm1_cuts = pair.2.marks := by
      simp [LevelTower.cuts, hhi_eq]
    obtain ⟨idx, hidx, hbeq⟩ := mem_zip_tail_iff_getElem.mp hb
    have hlc_len : (levels[m + 1]'hm1_lv).2.length = pair.2.marks.length := by
      rw [hlc_eq, hrow_hi, List.length_map]
    have hidx_lc : idx + 1 < (levels[m + 1]'hm1_lv).2.length := by omega
    set u := (levels[m + 1]'hm1_lv).2[idx]'(by omega)
    set v := (levels[m + 1]'hm1_lv).2[idx + 1]'hidx_lc
    have huv_mem : (u, v) ∈ (levels[m + 1]'hm1_lv).2.zip (levels[m + 1]'hm1_lv).2.tail :=
      mem_zip_tail_iff_getElem.mpr ⟨idx, hidx_lc, rfl⟩
    have hstep3 : u + 3 ≤ v := valid_local_step3 t hvalid hmin hreal hm1_lv huv_mem
    have hb1_eq : b.1 = pair.2.marks[idx]'(by omega) := by rw [hbeq]
    have hb2_eq : b.2 = pair.2.marks[idx + 1]'hidx := by rw [hbeq]
    have hb1_in_low : b.1 ∈ pair.1.marks := by
      have hmem_hi : b.1 ∈ t.cuts[m + 1]'hm1_cuts := by
        rw [hrow_hi, hb1_eq]; exact List.getElem_mem (by omega)
      simpa [hst_raw, hlow_eq] using hsub b.1 hmem_hi
    have hb2_in_low : b.2 ∈ pair.1.marks := by
      have hmem_hi : b.2 ∈ t.cuts[m + 1]'hm1_cuts := by
        rw [hrow_hi, hb2_eq]; exact List.getElem_mem hidx
      simpa [hst_raw, hlow_eq] using hsub b.2 hmem_hi
    have hu_def : u = pair.1.marks.idxOf b.1 := by
      have h1 : (levels[m + 1]'hm1_lv).2[idx]'(by omega) =
          (levels[m + 1]'hm1_lv).1.raw.idxOf ((t.cuts[m + 1]'hm1_cuts)[idx]'(by rw [hrow_hi]; omega)) := by
        simp [hlc_eq]
      simpa [u, hst_raw, hlow_eq, hrow_hi, hb1_eq] using h1
    have hv_def : v = pair.1.marks.idxOf b.2 := by
      have h2 : (levels[m + 1]'hm1_lv).2[idx + 1]'hidx_lc =
          (levels[m + 1]'hm1_lv).1.raw.idxOf ((t.cuts[m + 1]'hm1_cuts)[idx + 1]'(by rw [hrow_hi]; exact hidx)) := by
        simp [hlc_eq]
      simpa [v, hst_raw, hlow_eq, hrow_hi, hb2_eq] using h2
    have hv_lt : v < pair.1.marks.length := by
      rw [hv_def]; exact List.idxOf_lt_length_of_mem hb2_in_low
    have hlu : pair.1.marks[u]'(by omega) = b.1 := by
      simp [hu_def, List.getElem_idxOf]
    have hlv : pair.1.marks[v]'hv_lt = b.2 := by
      simp [hv_def, List.getElem_idxOf]
    have hge := filter_blocks_ge_sub pair.1 (by omega : u ≤ v) hv_lt
    rw [hlu, hlv] at hge
    omega
  · intro first hfirst b hb
    cases hrows : t.partition.rows with
    | nil => simp [hrows] at hfirst
    | cons r0 rest =>
      simp only [hrows, List.take_succ_cons, List.take_zero, List.mem_singleton] at hfirst
      subst first
      have h0_cuts : 0 < t.cuts.length := by simp [LevelTower.cuts, hrows]
      have h0_lv : 0 < levels.length := by omega
      obtain ⟨hlc_eq, _⟩ := hspec 0 h0_cuts
      have hst0 : (levels[0]'h0_lv).1 = Stage.bottom base := h0_st h0_cuts
      have hcut0 : t.cuts[0]'h0_cuts = r0.marks := by simp [LevelTower.cuts, hrows]
      have hlc_r0 : (levels[0]'h0_lv).2 = r0.marks := by
        rw [hlc_eq, hst0, hcut0]
        exact map_idxOf_bottom_eq r0
      have hb' : b ∈ (levels[0]'h0_lv).2.zip (levels[0]'h0_lv).2.tail := by
        simpa [blocksOf, hlc_r0] using hb
      exact valid_local_step3 t hvalid hmin hreal h0_lv hb'

/-- 在首段方向策略 .firstSegment 下，对塔 t 已实现的任一阶段 st（含顶层）中的第 i 个段 s，
若其左右原始坐标为 st.raw[i]? = some l 与 st.raw[i + 1]? = some h，
则在底层 base.items 上直接粗化 [l, h) 所得结果 BlockRule.coarsen base.items l h .firstSegment 等于 some s。 -/
theorem stage_segment_eq_direct_coarsen
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top st : Stage P}
    (hreal : t.stages? = some (levels, top))
    (hst : st ∈ levels.map Prod.fst ++ [top])
    {i l h : Nat} {s : Seg P}
    (hseg : st.items[i]? = some s) (hleft : st.raw[i]? = some l)
    (hright : st.raw[i+1]? = some h) :
    BlockRule.coarsen base.items l h .firstSegment = some s := by
  obtain ⟨hlev, htop⟩ := realize_direct_coarsen (stage_bottom_direct_coarsen base) hreal
  have hdc : StageDirectCoarsen base st := by
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hst
    rcases hst with ⟨entry, hentry, rfl⟩ | rfl
    · exact hlev entry hentry
    · exact htop
  obtain ⟨hlen, _, _, hblk⟩ := hdc
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hseg
  have hl_eq : st.raw[i]'(by omega) = l := by
    have h1 := List.getElem?_eq_getElem (by omega : i < st.raw.length)
    rw [hleft] at h1
    exact Option.some.inj h1.symm
  have hr_eq : st.raw[i + 1]'(by omega) = h := by
    have h2 := List.getElem?_eq_getElem (by omega : i + 1 < st.raw.length)
    rw [hright] at h2
    exact Option.some.inj h2.symm
  rw [← hl_eq, ← hr_eq, ← hget]
  exact hblk i hi

/-- 对满足 IsLocalCanonical t = true 的塔 t，若前 k 行切点（k ≤ t.cuts.length）按同一策略 dir 实现出阶段 st（保留原始坐标），
且重起规则 restart 满足 DepthShiftRank r restart k，
则从深度 0 与阶段 st 出发满足 Run restart dir 0 st rows 当且仅当 rows = t.cuts.drop k。 -/
theorem local_canonical_restart_cuts_iff
    {r restart : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower r dir base) (hc : IsLocalCanonical t = true)
    {k : Nat} {lower : List (Stage P × List Nat)} {st : Stage P}
    (hprefix : realize dir (Stage.bottom base) (t.cuts.take k) = some (lower,st))
    (hk : k ≤ t.cuts.length) (hshift : DepthShiftRank r restart k)
    (rows : List (List Nat)) :
    Run restart dir 0 st rows ↔ rows = t.cuts.drop k := by
  have hrun0 : Run r dir 0 (Stage.bottom base) t.cuts := run_of_localCanonical t hc
  have hrun_k : Run r dir k st (t.cuts.drop k) := by
    simpa using run_drop_of_realize_take hrun0 hprefix hk
  have hrun_restart : Run restart dir 0 st (t.cuts.drop k) :=
    run_shift_of_depthShiftRank hshift (j := 0) (by simpa using hrun_k)
  constructor
  · intro hrun
    exact run_unique restart hrun hrun_restart
  · intro heq
    rw [heq]
    exact hrun_restart

/-- 在首段方向策略 .firstSegment 下，对塔 t 已实现出的正深度层 upper（层号 k + 1）中满足 i + 1 < upper.items.length 的相邻两块，
第 i 块的收笔方向 t.closingDir? (k + 1) i 等于第 i + 1 块方向取反（(upper.items[i + 1]?).map (fun s => s.dir.flip)）。 -/
theorem realized_stage_seam
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top upper : Stage P} {k i : Nat}
    (hr : t.stages? = some (levels, top))
    (hs : (levels.map Prod.fst ++ [top])[k+1]? = some upper)
    (hi : i+1 < upper.items.length) :
    t.closingDir? (k+1) i = (upper.items[i+1]?).map (fun s => s.dir.flip) := by
  have hcut : t.cuts[k]? = some upper.raw := realize_stage_raw_eq_cut hr hs
  obtain ⟨hlev, htop⟩ := realize_direct_coarsen (stage_bottom_direct_coarsen base) hr
  have hdc : StageDirectCoarsen base upper := by
    have hmem : upper ∈ levels.map Prod.fst ++ [top] := List.mem_of_getElem? hs
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with ⟨entry, hentry, rfl⟩ | rfl
    · exact hlev entry hentry
    · exact htop
  obtain ⟨hlen, hpw, hbnd, hblk⟩ := hdc
  have hi1_raw : i + 1 < upper.raw.length := by omega
  have hi2_raw : i + 2 < upper.raw.length := by omega
  set q := upper.raw[i + 1]'hi1_raw
  have hq0 : upper.raw[i]'(by omega) < q :=
    (List.pairwise_iff_getElem.mp hpw) i (i + 1) (by omega) hi1_raw (by omega)
  have hq2 : q < upper.raw[i + 2]'hi2_raw :=
    (List.pairwise_iff_getElem.mp hpw) (i + 1) (i + 2) hi1_raw hi2_raw (by omega)
  have hq2_le : upper.raw[i + 2]'hi2_raw ≤ base.items.length :=
    hbnd _ (List.getElem_mem hi2_raw)
  have hq_pos : 0 < q := by omega
  have hq_lt : q < base.items.length := by omega
  obtain ⟨hl, hdir_next⟩ := coarsen_first_dir (hblk (i + 1) hi)
  have hdir_eq : (upper.items[i + 1]'hi).dir = (base.items[q]'hq_lt).dir := hdir_next
  unfold LevelTower.closingDir?
  simp only [hcut, bind, Option.bind, List.getElem?_eq_getElem hi1_raw,
    List.getElem?_eq_getElem hi, Option.map_some]
  obtain ⟨m, hm⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm_lt : m < base.items.length := by omega
  have hm1_lt : m + 1 < base.items.length := by omega
  have hch := List.isChain_iff_getElem.mp base.alternating m hm1_lt
  have hneq : (base.items[m]'hm_lt).dir ≠ (base.items[q]'hq_lt).dir := by
    simpa [hm] using hch
  rw [show upper.raw[i + 1]'hi1_raw = m + 1 from hm]
  simp only [closingDirBefore?, List.getElem?_eq_getElem hm_lt, Option.map_some,
    Option.some.injEq, hdir_eq]
  cases ha : (base.items[m]'hm_lt).dir <;> cases hb : (base.items[q]'hq_lt).dir <;>
    simp_all [Dir.flip]

/-- 对任意塔快照函数 snap、历史 h、原始切点 j 与切点行下标 lo ≤ hi（第 k 个切点行是 (snap h).cuts[k]?，按本模块口径对应层号 k + 1），
若 cutPresent snap hi j h = true 且满足 Chan.Defs.Path.Confirmed (cutPresent snap hi j) h（在全部有限延拓中保持为 true），
则第 lo 个切点行同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。
这里的确认指 Path.Confirmed 下的切点存在稳定性，不是规则接口的 BlockRule.confirmed 标志。 -/
theorem confirmed_present_cut_descends {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true)
    (hstable : Chan.Defs.Path.Confirmed (cutPresent snap hi j) h) :
    cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h := by
  have hlo : cutPresent snap lo j h = true := cutPresent_mono snap hle h hpos
  refine ⟨hlo, ?_⟩
  intro tail
  have hhi_tail : cutPresent snap hi j (h ++ tail) = true := by
    rw [hstable tail, hpos]
  rw [cutPresent_mono snap hle (h ++ tail) hhi_tail, hlo]

/-- 在嵌套切点族 part : NestedCuts n 中，
对上层第 k 行（part.rows[k]? = some high）中的任意块 b ∈ blocksOf high 与任一严格更低层 i < k（part.rows[i]? = some low），
blocksOf low 中恰有一个块 c 满足 b.1 ≤ c.1 ∧ c.2 = b.2。 -/
theorem parent_has_unique_rightmost_descendant {n : Nat} (part : NestedCuts n)
    {i k : Nat} {low high : CutChain n} (hlt : i < k)
    (hl : part.rows[i]? = some low) (hh : part.rows[k]? = some high)
    {b : Nat × Nat} (hb : b ∈ blocksOf high) :
    ∃! c : Nat × Nat, c ∈ blocksOf low ∧ b.1 ≤ c.1 ∧ c.2 = b.2 := by
  have hsub := nested_trans part (Nat.le_of_lt hlt) hl hh
  have hblt : b.1 < b.2 := blocksOf_lt high b hb
  obtain ⟨m_hi, hm_hi, hbeq⟩ := mem_zip_tail_iff_getElem.mp hb
  have hb1_mem : b.1 ∈ low.marks := hsub b.1 (by rw [hbeq]; exact List.getElem_mem (by omega))
  have hb2_mem : b.2 ∈ low.marks := hsub b.2 (by rw [hbeq]; exact List.getElem_mem hm_hi)
  obtain ⟨i1, hi1, h1eq⟩ := List.mem_iff_getElem.mp hb1_mem
  obtain ⟨i2, hi2, h2eq⟩ := List.mem_iff_getElem.mp hb2_mem
  have hp : low.marks.Pairwise (· < ·) := List.isChain_iff_pairwise.mp low.increasing
  have hi12 : i1 < i2 := idx_lt_of_getElem_lt hp hi1 hi2 (by omega)
  have hm_lt : (i2 - 1) + 1 < low.marks.length := by omega
  refine ⟨(low.marks[i2 - 1]'(by omega), low.marks[(i2 - 1) + 1]'hm_lt), ?_, ?_⟩
  · refine ⟨mem_zip_tail_iff_getElem.mpr ⟨i2 - 1, hm_lt, rfl⟩, ?_, ?_⟩
    · rw [← h1eq]
      exact getElem_le_of_pairwise_lt hp hi1 (by omega) (by omega)
    · simpa [show (i2 - 1) + 1 = i2 by omega] using h2eq
  · rintro c ⟨hc_mem, _, hc2⟩
    obtain ⟨m', hm', rfl⟩ := mem_zip_tail_iff_getElem.mp hc_mem
    have heq : low.marks[m' + 1]'hm' = low.marks[(i2 - 1) + 1]'hm_lt := by
      simpa [show (i2 - 1) + 1 = i2 by omega, h2eq] using hc2
    have hm_eq : m' + 1 = (i2 - 1) + 1 := idx_eq_of_getElem_eq hp hm' hm_lt heq
    have hm'_eq : m' = i2 - 1 := by omega
    subst hm'_eq
    rfl

/-- 对任意规则 r、粗化方向策略 dir 与底层交替段列 base，在各行锚定于 0 且可实现的 LevelTower 语义下，
空塔 emptyTower r dir base 满足 IsLocalCanonical = true，
当且仅当所有满足 ValidDecomp t = true 的塔 t : LevelTower r dir base 均满足 t.cuts = []。 -/
theorem empty_canonical_iff_all_valid_empty
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    IsLocalCanonical (emptyTower r dir base) = true ↔
      ∀ t : LevelTower r dir base, ValidDecomp t = true → t.cuts = [] := by
  have hempty_iff : IsLocalCanonical (emptyTower r dir base) = true ↔
      r.ends 0 base.items [] 0 = [] := by
    simp [IsLocalCanonical, emptyTower, LevelTower.stages?, LevelTower.cuts,
      realize, Stage.bottom]
  rw [hempty_iff]
  constructor
  · intro he t hvalid
    cases hrows : t.partition.rows with
    | nil => simp [LevelTower.cuts, hrows]
    | cons first rest =>
      unfold ValidDecomp LevelTower.stages? at hvalid
      simp only [LevelTower.cuts, hrows, List.map_cons, realize, bind, Option.bind] at hvalid
      cases hasc : (Stage.bottom base).ascend dir first.marks with
      | none => simp [hasc] at hvalid
      | some p =>
        obtain ⟨lc, up⟩ := p
        simp only [hasc] at hvalid
        cases hrest : realize dir up (rest.map CutChain.marks) with
        | none => simp [hrest] at hvalid
        | some q =>
          obtain ⟨lv', top'⟩ := q
          simp only [hrest, List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hvalid
          obtain ⟨hlen, _, hlc, _⟩ := ascend_extract hasc
          have hlc_eq : lc = first.marks := by
            rw [hlc]
            exact map_idxOf_bottom_eq first
          have hanch : first.marks.head? = some 0 :=
            t.anchored first (by rw [hrows]; exact List.mem_cons_self)
          cases hm : first.marks with
          | nil => simp [hm] at hanch
          | cons a tail =>
            rw [hm] at hanch hlen
            simp only [List.head?_cons, Option.some.injEq] at hanch
            subst a
            cases tail with
            | nil => simp at hlen
            | cons j js =>
              have hch := first.increasing
              rw [hm, List.isChain_cons_cons] at hch
              have hj_le : j ≤ base.items.length :=
                first.bounded j (by rw [hm]; exact List.mem_cons_of_mem _ List.mem_cons_self)
              have hfirst_valid := hvalid.1
              rw [hlc_eq, hm] at hfirst_valid
              simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons,
                List.all_cons, Bool.and_eq_true_iff, List.take_zero, List.reverse_nil] at hfirst_valid
              cases hrank : r.rank 0 base.items [] 0 j with
              | none => simp [hrank, Stage.bottom] at hfirst_valid
              | some sc =>
                have hmem := ranked_mem r hch.1 hj_le hrank
                rw [he] at hmem
                simp at hmem
  · intro hall
    by_contra hne
    cases he : r.ends 0 base.items [] 0 with
    | nil => exact hne he
    | cons head tail =>
      obtain ⟨j, sc⟩ := head
      have hmem : (j, sc) ∈ r.ends 0 base.items [] 0 := by rw [he]; exact List.mem_cons_self
      obtain ⟨hj_pos, hj_le, hrank⟩ := mem_ends r 0 base.items hmem
      let row : CutChain base.items.length :=
        ⟨[0, j], by simp, by simp [hj_pos], by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Nat.zero_le _
          · exact hj_le⟩
      obtain ⟨seg, hcoarsen⟩ := coarsen_exists (xs := base.items) (dir := dir) hj_pos hj_le
      have hasc : (Stage.bottom base).ascend dir [0, j] = some ([0, j], ⟨[seg], [0, j]⟩) := by
        have hidx0 : (List.range (base.items.length + 1)).idxOf 0 = 0 :=
          idxOf_range_eq (Nat.zero_lt_succ base.items.length)
        have hidxj : (List.range (base.items.length + 1)).idxOf j = j :=
          idxOf_range_eq (Nat.lt_succ_of_le hj_le)
        have hj_lt : j < base.items.length + 1 := Nat.lt_succ_of_le hj_le
        unfold Stage.ascend
        simp [Stage.bottom, hj_lt, hidx0, hidxj, hcoarsen]
      let t : LevelTower r dir base :=
        ⟨⟨[row], by simp⟩,
         by intro x hx; simp only [List.mem_singleton] at hx; subst x; rfl,
         by simp [row, realize, hasc]⟩
      have hvalid : ValidDecomp t = true := by
        unfold ValidDecomp LevelTower.stages?
        simp only [t, LevelTower.cuts, row, List.map_cons, List.map_nil, realize, hasc,
          bind, Option.bind, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil,
          List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.take_zero,
          List.reverse_nil, Bool.and_true]
        simp [Stage.bottom, hrank]
      have hcuts := hall t hvalid
      simp [t, LevelTower.cuts, row] at hcuts

end

end Chan.Proofs.LevelTowerBasics
