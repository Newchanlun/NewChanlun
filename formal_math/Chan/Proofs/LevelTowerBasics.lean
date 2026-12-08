module

public import Chan.Proofs.CanonicalTowerHistory
public import Chan.Proofs.CutChainBasics

/-!
# 级别塔基础性质

本模块给出级别塔已实现层的交替与衔接、合法塔的三倍覆盖与首行宽度、直接粗化等价、
重起运行后缀等价、稳定切点存在下传、父块最右后代唯一性与空塔规范等价。
-/

namespace Chan.Proofs.LevelTowerBasics

open Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-- 比较绝对深度 k+j 与重起深度 j 的评分；运行切点只依赖这个条件。 -/
def DepthShiftRank (r restart : BlockRule.{u}) (k : Nat) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
    (i stop : Nat), restart.rank j xs past i stop = r.rank (k+j) xs past i stop

/-- 重起规则在局部深度 j 的评分和确认，与原规则在绝对深度 k+j 一致。 -/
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

public section

/-- 合法塔在三段下界下满足各行之间的三倍覆盖，且首行每块至少跨三个底层段。 -/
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

/-- 在已实现的第 k 层用匹配的规则从深度零重起，保留原始坐标，其唯一运行切点表正是原规范塔的后缀。 -/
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

/-- 对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。 -/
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

/-- 锁定父块后，任一下层中恰有一个包含于父块且与之共享右边界的块。 -/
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

/-- 在固定的锚零塔语义中，空塔规范当且仅当同一输入没有非空合法塔。 -/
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
