module

public import Chan.Defs.Limits.Liveness
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.SameLevel

/-!
# 规范塔存在唯一的一般基础与规则确定性引理

本模块承接 `#2486`（依据 `#2475`），在主干 `Chan.Defs.Level.IsLocalCanonical`
（塔顶只检查起点 0）与主干无自由参数的 `Chan.Defs.Limits.CanonicalUniqueSpec` 上，
建立逐层行走唯一性、切点唯一性、塔对象外延相等、一般存在唯一性，以及无上限规则
与同级别规则的规则级确定性和三段下界。

底层量化范围为任意有限方向交替段列 `AltSeq P`（含空列，不要求相邻段共端）；
层内规则性质（`DeterministicRule`、`MinThree`）量化一般段列 `List (Seg A)`。
无上限规则 `noCapRule` 位于 `Type 0`，其余一般引理宇宙多态。
同级别规则在正目标深度上的提升以委托子规则满足确定性与三段下界为前提。
-/

@[expose] public section

namespace Chan.Proofs.CanonicalTower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Path

universe u

section WalkAndUnique

variable {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))

/-- 局部上下文下全部取最大优先级的合法块尾下标列表。 -/
def winners (p : List Nat) (i : Nat) : List Nat :=
  ((r.ends k xs p i).filter (fun q => r.preferred k xs p i q.1)).map Prod.fst

/-- 从起点 `i` 与既往逆序切点 `p` 出发，按唯一占优块尾向前推进直至无合法块尾的行走轨迹。 -/
inductive Walk : List Nat → Nat → List Nat → Prop where
  | stop {p i} : r.ends k xs p i = [] → Walk p i []
  | step {p i j js} : winners r k xs p i = [j] → Walk (i :: p) j js → Walk p i (j :: js)

/-- 同一上下文下的占优行走轨迹唯一。 -/
theorem walk_unique {p i a b} (ha : Walk r k xs p i a) (hb : Walk r k xs p i b) : a = b := by
  induction ha generalizing b with
  | stop h =>
    cases hb with
    | stop => rfl
    | step h' _ => simp [winners, h] at h'
  | step h _ ih =>
    cases hb with
    | stop h' => simp [winners, h'] at h
    | step h' ht =>
      rw [h] at h'
      simp only [List.cons.injEq, and_true] at h'
      subst_vars
      rw [ih ht]

/-- `DeterministicBlocks` 的尾部后缀导出对应占优行走。 -/
theorem blocks_walk_aux (pre : List Nat) (i : Nat) (tail : List Nat)
    (h : DeterministicBlocks r k xs (pre ++ i :: tail) = true) :
    Walk r k xs pre.reverse i tail := by
  induction tail generalizing pre i with
  | nil =>
    have hh := (Bool.and_eq_true_iff.mp h).2
    have hh := List.all_eq_true.mp hh (i, pre.length) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp))
    simp at hh
    exact .stop hh
  | cons j js ih =>
    have hh := (Bool.and_eq_true_iff.mp h).2
    have hh := List.all_eq_true.mp hh (i, pre.length) (List.mk_mem_zipIdx_iff_getElem?.mpr (by simp))
    simp at hh
    apply Walk.step (j := j) (by simpa [winners] using hh)
    simpa using ih (pre ++ [i]) j (by simpa using h)

/-- 任一通过 `DeterministicBlocks` 的切点行均以 0 起首并构成合法行走。 -/
theorem blocks_walk {marks} (h : DeterministicBlocks r k xs marks = true) :
    ∃ tail, marks = 0 :: tail ∧ Walk r k xs [] 0 tail := by
  have hh := (Bool.and_eq_true_iff.mp h).1
  cases marks with
  | nil => simp at hh
  | cons a t =>
    change decide ((a :: t).head? = some 0) = true at hh
    simp at hh
    subst a
    exact ⟨t, rfl, blocks_walk_aux r k xs [] 0 t h⟩

/-- 同一层输入上，任意两条通过 `DeterministicBlocks` 的切点行相等，无需规则级确定性。 -/
theorem unique_local_row {a b} (ha : DeterministicBlocks r k xs a = true)
    (hb : DeterministicBlocks r k xs b = true) : a = b := by
  obtain ⟨ta, rfl, wa⟩ := blocks_walk r k xs ha
  obtain ⟨tb, rfl, wb⟩ := blocks_walk r k xs hb
  rw [walk_unique r k xs wa wb]

/-- 属于 `r.ends` 的块尾满足严格递增、不越界且有对应评分。 -/
theorem mem_ends {p i j sc} (h : (j, sc) ∈ r.ends k xs p i) :
    i < j ∧ j ≤ xs.length ∧ r.rank k xs p i j = some sc := by
  obtain ⟨n, hn, hv⟩ := List.mem_filterMap.mp h
  simp only [List.mem_range] at hn
  split at hv
  next hp =>
    cases he : r.rank k xs p i n with
    | none => simp [he] at hv
    | some v => simp [he] at hv; obtain ⟨rfl, rfl⟩ := hv; exact ⟨hp, by omega, he⟩
  next => simp at hv

/-- 唯一占优块尾必然出自 `r.ends`。 -/
theorem winner_mem {p i j} (h : winners r k xs p i = [j]) :
    ∃ sc, (j, sc) ∈ r.ends k xs p i := by
  have hj : j ∈ winners r k xs p i := by simp [h]
  obtain ⟨⟨a, sc⟩, hm, eq⟩ := List.mem_map.mp hj
  subst j
  exact ⟨sc, (List.mem_filter.mp hm).1⟩

/-- 规则级确定性保证从任意上下文出发总存在占优行走。 -/
theorem walk_exists (hd : DeterministicRule r) (p : List Nat) (i : Nat) :
    ∃ tail, Walk r k xs p i tail := by
  by_cases he : r.ends k xs p i = []
  · exact ⟨[], .stop he⟩
  · have hl : (winners r k xs p i).length = 1 := by simpa [winners] using hd k xs p i he
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨sc, hm⟩ := winner_mem r k xs hj
    have ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    obtain ⟨tail, ht⟩ := walk_exists hd (i :: p) j
    exact ⟨j :: tail, .step hj ht⟩
termination_by xs.length - i

end WalkAndUnique

section TowerRunAndUniqueness

variable {P : Type u} [LinearOrder P] (r : BlockRule.{u}) {dir : CoarseDirPolicy}

/-- 成功上升一层时，局部切点至少含两点，且原始行可由局部切点经 `s.raw` 精确还原。 -/
theorem ascend_info (s : Stage P) (row lc : List Nat) (up : Stage P)
    (h : s.ascend dir row = some (lc, up)) :
    2 ≤ lc.length ∧ row = lc.map (fun i => s.raw[i]?.getD 0) := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · rename_i good
    simp at good
    let cuts := row.map (fun j => s.raw.idxOf j)
    change ((cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).bind
      (fun bs => some (cuts, Stage.mk bs row)) = some (lc, up) at h
    generalize he : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir) = v at h
    cases v with
    | none => contradiction
    | some bs =>
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      constructor
      · simpa [cuts] using good.1
      · simp only [cuts, List.map_map]
        symm
        conv_rhs => rw [← List.map_id (l := row)]
        apply List.map_congr_left
        intro j hj
        have hm : j ∈ s.raw := by simpa using good.2 j hj
        simp [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm), List.getElem_idxOf]

/-- 逐层按局部确定性向上粗化并在塔顶起点 0 无合法块尾时终止的运行轨迹。 -/
inductive Run (dir : CoarseDirPolicy) : Nat → Stage P → List (List Nat) → Prop where
  | top {k s} : r.ends k s.items [] 0 = [] → Run dir k s []
  | next {k s row tail lc up} : s.ascend dir row = some (lc, up) →
      DeterministicBlocks r k s.items lc = true → Run dir (k + 1) up tail → Run dir k s (row :: tail)

/-- 只要能完成一层上升且通过局部确定性，该层从起点 0 出发必有合法块尾。 -/
theorem initial_nonempty (k : Nat) {s : Stage P} {row lc up}
    (hs : s.ascend dir row = some (lc, up)) (hc : DeterministicBlocks r k s.items lc = true) :
    r.ends k s.items [] 0 ≠ [] := by
  obtain ⟨t, rfl, w⟩ := blocks_walk r k s.items hc
  have hl := (ascend_info s row _ up hs).1
  cases w with
  | stop => simp at hl
  | step h _ => intro e; simp [winners, e] at h

/-- 同一阶段、层深与方向策略下，任意两条 `Run` 轨迹的切点表相等。 -/
theorem run_unique {k : Nat} {s : Stage P} {a b}
    (ha : Run r dir k s a) (hb : Run r dir k s b) : a = b := by
  induction ha generalizing b with
  | top e =>
    cases hb with
    | top => rfl
    | next hs hc _ => exact False.elim (initial_nonempty r _ hs hc e)
  | next hs hc _ ih =>
    cases hb with
    | top e => exact False.elim (initial_nonempty r _ hs hc e)
    | next hs' hc' ht' =>
      have ec := unique_local_row r _ _ hc hc'
      subst_vars
      have er := (ascend_info _ _ _ _ hs).2.trans (ascend_info _ _ _ _ hs').2.symm
      subst_vars
      rw [hs] at hs'
      simp at hs'
      subst_vars
      rw [ih ht']

/-- 切点块检查辅助谓词（与 `DeterministicBlocks` 逐元素谓词等价）。 -/
def blockTest (k : Nat) (xs : List (Seg P)) (marks : List Nat) (p : Nat × Nat) : Bool :=
  let past := (marks.take p.2).reverse
  match marks[p.2 + 1]? with
  | some j => decide (winners r k xs past p.1 = [j])
  | none => (r.ends k xs past p.1).isEmpty

/-- 占优行走满足 `blockTest` 的逐位置检查。 -/
theorem walk_checks (k : Nat) (xs : List (Seg P)) (pre : List Nat) {i tail}
    (w : Walk r k xs pre.reverse i tail) :
    ((i :: tail).zipIdx pre.length).all (blockTest r k xs (pre ++ i :: tail)) = true := by
  induction tail generalizing pre i with
  | nil => cases w with | stop h => simp [blockTest, h]
  | cons j js ih =>
    cases w with
    | step h ht =>
      simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff]
      refine ⟨by simpa [blockTest] using h, ?_⟩
      simpa using ih (pre ++ [i]) (by simpa using ht)

/-- 从 0 出发的占优行走直接给出 `DeterministicBlocks = true`。 -/
theorem blocks_of_walk (k : Nat) (xs : List (Seg P)) {tail} (w : Walk r k xs [] 0 tail) :
    DeterministicBlocks r k xs (0 :: tail) = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl, walk_checks r k xs [] w⟩

/-- 接口律蕴含每个合法块至少跨越 3 段。 -/
theorem min3_of_laws (k : Nat) (xs : List (Seg P)) (h : InterfaceLaws r) {p i j sc}
    (hr : r.rank k xs p i j = some sc) : i + 3 ≤ j := by
  have hw := h k xs xs (⟨id, fun _ _ => Iff.rfl⟩ : OrderEmb P P) p i j
  simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hw
  have hseed := hw.1.1.1.2
  simp [hr] at hseed
  exact hseed.1

/-- 若每个合法块至少跨越 3 段，则行走步数的 3 倍不超过剩余长度。 -/
theorem walk_size (k : Nat) (xs : List (Seg P)) {p i tail} (w : Walk r k xs p i tail)
    (step3 : ∀ p i j sc, r.rank k xs p i j = some sc → i + 3 ≤ j) (hi : i ≤ xs.length) :
    i + 3 * tail.length ≤ xs.length := by
  induction w with
  | stop => simpa using hi
  | step h _ ih =>
    obtain ⟨sc, hm⟩ := winner_mem r k xs h
    obtain ⟨_, hb, hr⟩ := mem_ends r k xs hm
    have := step3 _ _ _ _ hr
    have := ih hb
    simp only [List.length_cons]
    omega

/-- 只要起止边界满足 `i < j ≤ xs.length`，粗化段必存在。 -/
theorem coarsen_exists (xs : List (Seg P)) (dir : CoarseDirPolicy) {i j : Nat}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ v, BlockRule.coarsen xs i j dir = some v := by
  have hn : xs.extract i j ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp [List.extract] at hl
    omega
  unfold BlockRule.coarsen
  simp only [hij, hj, true_and, ↓reduceIte]
  cases e : xs.extract i j with
  | nil => contradiction
  | cons a tail => exact ⟨_, rfl⟩

/-- 若起点 `i ≤ xs.length`，则占优行走从 `i` 起的切点严格递增且均不越界，每一块可粗化为一段。 -/
theorem walk_geometry (k : Nat) (xs : List (Seg P)) (dir : CoarseDirPolicy) {p i tail}
    (w : Walk r k xs p i tail) (hi : i ≤ xs.length) :
    (i :: tail).IsChain (· < ·) ∧ (∀ a ∈ i :: tail, a ≤ xs.length) ∧
    ∃ bs, (((i :: tail).zip tail).mapM (fun edge => BlockRule.coarsen xs edge.1 edge.2 dir)) = some bs ∧
      bs.length = tail.length := by
  induction w with
  | stop => exact ⟨.singleton _, by simpa, [], rfl, rfl⟩
  | @step p i j js h _ ih =>
    obtain ⟨v, hm⟩ := winner_mem r k xs h
    obtain ⟨lt, bound, _⟩ := mem_ends r k xs hm
    obtain ⟨chain, all, bs, eq, len⟩ := ih bound
    obtain ⟨b, hb⟩ := coarsen_exists xs dir lt bound
    exact ⟨.cons_cons lt chain, by simpa using And.intro hi all, b :: bs, by simp [hb, eq], by simp [len]⟩

/-- 局部确定性切点行中的每一块均具非空评分。 -/
theorem rank_valid (k : Nat) (xs : List (Seg P)) {cuts : List Nat}
    (hc : DeterministicBlocks r k xs cuts = true) :
    (cuts.zip cuts.tail).zipIdx.all
      (fun e => (r.rank k xs (cuts.take e.2).reverse e.1.1 e.1.2).isSome) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨⟨i, j⟩, n⟩ h
  have hz := List.mk_mem_zipIdx_iff_getElem?.mp h
  obtain ⟨hi, hj⟩ := List.getElem?_zip_eq_some.mp hz
  have hb := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 (i, n) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  have hj' : cuts[n + 1]? = some j := by simpa using hj
  change (match cuts[n + 1]? with
    | some l => decide (winners r k xs (cuts.take n).reverse i = [l])
    | none => _) = true at hb
  simp only [hj', decide_eq_true_eq] at hb
  obtain ⟨sc, hs⟩ := winner_mem r k xs hb
  simp [(mem_ends r k xs hs).2.2]

/-- 阶段坐标不变式：以 0 起首、比段数多 1、严格递增且不越底层长度上界。 -/
structure Good (bound : Nat) (s : Stage P) : Prop where
  starts : s.raw[0]? = some 0
  len : s.raw.length = s.items.length + 1
  sorted : s.raw.Pairwise (· < ·)
  bounded : ∀ a ∈ s.raw, a ≤ bound

/-- 由良构阶段上的一步以上占优行走构造对应的 `CutChain` 与上升后的良构阶段。 -/
theorem lift_row (k : Nat) (dir : CoarseDirPolicy) {s : Stage P} {n : Nat} (g : Good n s) {j js}
    (w : Walk r k s.items [] 0 (j :: js)) :
    ∃ (row : CutChain n) (up : Stage P), row.anchoredZero ∧ (∀ x ∈ row.marks, x ∈ s.raw) ∧
      s.ascend dir row.marks = some (0 :: j :: js, up) ∧ Good n up ∧
      up.raw = row.marks ∧ up.items.length = (j :: js).length := by
  let lc := 0 :: j :: js
  let f := fun (i : Nat) => s.raw[i]?.getD 0
  obtain ⟨ch, bounds, bs, eq, hb⟩ := walk_geometry r k s.items dir w (Nat.zero_le _)
  have inside (i) (hi : i ∈ lc) : i < s.raw.length := by rw [g.len]; have := bounds i hi; omega
  have fe (i) (hi : i ∈ lc) : f i = s.raw[i]'(inside i hi) := by
    simp [f, List.getElem?_eq_getElem (inside i hi)]
  have nd : s.raw.Nodup := g.sorted.imp (fun h => Nat.ne_of_lt h)
  have fi (i) (hi : i ∈ lc) : s.raw.idxOf (f i) = i := by rw [fe i hi]; exact nd.idxOf_getElem _ _
  have sub (a) (ha : a ∈ lc.map f) : a ∈ s.raw := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [fe i hi]; exact List.getElem_mem _
  have f0 : f 0 = 0 := by simp [f, g.starts]
  have sr : (lc.map f).IsChain (· < ·) := by
    apply (List.isChain_map f).mpr
    exact ch.imp_of_mem_imp fun a b ha hb' lt => by
      rw [fe a ha, fe b hb']; exact g.sorted.rel_get_of_lt lt
  let row : CutChain n := ⟨lc.map f, by simp [lc], sr, fun a ha => g.bounded a (sub a ha)⟩
  let up : Stage P := ⟨bs, row.marks⟩
  have rd : row.marks = lc.map f := rfl
  have inv : row.marks.map (fun x => s.raw.idxOf x) = lc := by
    rw [rd, List.map_map]
    conv_rhs => rw [← List.map_id lc]
    exact List.map_congr_left fi
  have an : row.anchoredZero := by simp [CutChain.anchoredZero, rd, lc, f0]
  have len : row.marks.length = lc.length := by simp [rd]
  have ha : s.ascend dir row.marks = some (lc, up) := by
    have al : row.marks.all (fun x => s.raw.contains x) = true :=
      List.all_eq_true.mpr (by intro x hx; simpa using sub x hx)
    have gn : (row.marks.length < 2) = False := by simp [len, lc]
    unfold Stage.ascend
    simp only [gn, decide_false, al, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, inv]
    change ((List.mapM _ ((0 :: j :: js).zip (j :: js))) : Option (List (Seg P))).bind _ = _
    rw [eq]
    rfl
  exact ⟨row, up, an, sub, ha, ⟨by simp [up, rd, lc, f0], by simp [up, len, lc, hb],
    List.isChain_iff_pairwise.mp sr, row.bounded⟩, rfl, hb⟩

/-- 嵌套且逐行锚定 0 的切点链列表归纳谓词。 -/
inductive Fit {n : Nat} : List Nat → List (CutChain n) → Prop where
  | nil {raw} : Fit raw []
  | cons {raw row rest} : row.anchoredZero → (∀ i ∈ row.marks, i ∈ raw) → Fit row.marks rest →
      Fit raw (row :: rest)

/-- `Fit` 蕴含每行均锚定 0。 -/
theorem Fit.anch {n} {raw} {rows : List (CutChain n)} (f : Fit raw rows) :
    ∀ row ∈ rows, row.anchoredZero := by
  induction f with
  | nil => simp
  | cons ha _ _ ih => simpa using And.intro ha ih

/-- `Fit` 蕴含相邻切点行满足子集嵌套关系。 -/
theorem Fit.nest {n} {raw} {rows : List (CutChain n)} (f : Fit raw rows) :
    ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := by
  induction f with
  | nil => simp
  | @cons raw row rest _ _ ht ih =>
    cases rest with
    | nil => simp
    | cons b rs =>
      cases ht with
      | cons _ sub _ => simpa using And.intro sub ih

/-- 单层局部确定性检查缩写。 -/
abbrev okR (e : (Stage P × List Nat) × Nat) : Bool :=
  DeterministicBlocks r e.2 e.1.1.items e.1.2

/-- 单层块语言合法性检查缩写。 -/
abbrev okV (e : (Stage P × List Nat) × Nat) : Bool :=
  (e.1.2.zip e.1.2.tail).zipIdx.all fun p =>
    (r.rank e.2 e.1.1.items (e.1.2.take p.2).reverse p.1.1 p.1.2).isSome

end TowerRunAndUniqueness

section LocalCanonicalCore

variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

private theorem run_of_realize_zero {k : Nat} {s top : Stage P}
    {rows : List (List Nat)} {lv : List (Stage P × List Nat)}
    (hr : realize dir s rows = some (lv, top))
    (hrows : (lv.zipIdx k).all (okR r) = true)
    (htop : r.ends (k + lv.length) top.items [] 0 = []) :
    Run r dir k s rows := by
  induction rows generalizing k s lv with
  | nil =>
    simp [realize] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact .top (by simpa using htop)
  | cons row rows ih =>
    cases hs : s.ascend dir row with
    | none => simp [realize, hs] at hr
    | some pair =>
      obtain ⟨lc, up⟩ := pair
      cases er : realize dir up rows with
      | none => simp [realize, hs, er] at hr
      | some pair =>
        obtain ⟨lv', top'⟩ := pair
        simp [realize, hs, er] at hr
        obtain ⟨rfl, rfl⟩ := hr
        simp only [List.zipIdx_cons, List.all_cons, Bool.and_eq_true_iff] at hrows
        exact .next hs hrows.1
          (ih er hrows.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htop))

/-- 主干 `IsLocalCanonical` 塔对应从底层 0 级出发的 `Run` 轨迹。 -/
theorem run_of_localCanonical (t : LevelTower r dir base) (hc : IsLocalCanonical t = true) :
    Run r dir 0 (Stage.bottom base) t.cuts := by
  unfold IsLocalCanonical LevelTower.stages? at hc
  split at hc
  · contradiction
  · rename_i lv top he
    exact run_of_realize_zero he (Bool.and_eq_true_iff.mp hc).1
      (by simpa using (Bool.and_eq_true_iff.mp hc).2)

/-- Z2（主干版）：同一底层、规则和粗化方向策略下，任意两座满足主干 `IsLocalCanonical` 的塔切点相同；
不需要规则级确定性或合法性前提。 -/
theorem sameCuts_of_localCanonical (a b : LevelTower r dir base)
    (ha : IsLocalCanonical a = true) (hb : IsLocalCanonical b = true) :
    a.sameCuts b :=
  run_unique r (run_of_localCanonical a ha) (run_of_localCanonical b hb)

/-- 同一底层、规则和粗化方向策略下，任意两座主干 `LocalCanonicalDecomp` 塔切点相同。 -/
theorem sameCuts_of_localCanonicalDecomp (a b : LocalCanonicalDecomp r dir base) :
    a.val.sameCuts b.val :=
  sameCuts_of_localCanonical a.val b.val a.property.2 b.property.2

/-- 规则级三段下界：量化任意价格载体、层深、一般段列、历史和候选起止边界。 -/
def MinThree (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat)
    (i j sc : Nat), r.rank k xs past i j = some sc → i + 3 ≤ j

private theorem construct_localCanonical {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i + 3 ≤ j) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      Fit s.raw rows ∧ realize dir s (rows.map CutChain.marks) = some (lv, top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      r.ends (k + lv.length) top.items [] 0 = [] := by
  obtain ⟨tail, w⟩ := walk_exists r k s.items hd [] 0
  cases tail with
  | nil =>
    cases w with
    | stop he => exact ⟨[], [], s, .nil, rfl, rfl, rfl, he⟩
  | cons j js =>
    obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_row r k dir g w
    have sz := walk_size r k s.items w (hmin k s.items) (Nat.zero_le _)
    have smaller : up.items.length < s.items.length := by
      rw [len]; simp at sz ⊢; omega
    obtain ⟨rows, lv, top, fit, real, det, valid, done⟩ := construct_localCanonical up (k + 1) good hd hmin
    have chk := blocks_of_walk r k s.items w
    refine ⟨row :: rows, (s, 0 :: j :: js) :: lv, top, .cons anch sub (raw ▸ fit), ?_, ?_, ?_, ?_⟩
    · simp [realize, asc, real]
    · exact Bool.and_eq_true_iff.mpr ⟨chk, det⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk, valid⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
termination_by s.items.length

/-- 与主干 `CanonicalUniqueSpec` 使用同一切点唯一性结论，直接陈述在底层有限交替段列上，
不加历史抽取或接口律前件。 -/
abbrev LocalCanonicalUnique (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) : Prop :=
  ∃ a : LocalCanonicalDecomp r dir base, ∀ b : LocalCanonicalDecomp r dir base, a.val.sameCuts b.val

/-- Z3（主干版）：规则级确定性与当前价格载体上的三段下界足以保证主干 `LocalCanonicalDecomp`
的存在与切点唯一；允许所得规范塔为空塔。 -/
theorem localCanonical_exists_unique (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i + 3 ≤ j) :
    LocalCanonicalUnique r dir base := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
  obtain ⟨rows, lv, top, fit, he, det, valid, htop⟩ :=
    construct_localCanonical (dir := dir) (Stage.bottom base) 0 gb hd hmin
  let t : LevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have vt : ValidDecomp t = true := by simpa [ValidDecomp, st] using valid
  have ct : IsLocalCanonical t = true := by
    simp only [IsLocalCanonical, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨⟨t, vt, ct⟩, fun b => sameCuts_of_localCanonical _ _ ct b.property.2⟩

/-- 规则级确定性与 `MinThree` 蕴含对任意历史抽取器满足主干 `CanonicalUniqueSpec`。 -/
theorem canonicalUniqueSpec_of_det_minThree (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec r dir extract := by
  intro _laws h
  exact localCanonical_exists_unique hd (hm (A := P))

end LocalCanonicalCore

section ExtensionalityAndEmptyTower

variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-- 切点表相等蕴含 `CutChain` 对象相等。 -/
theorem cutChain_eq_of_marks {n : Nat} {a b : CutChain n} (h : a.marks = b.marks) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

/-- 各行切点表逐行相等蕴含 `NestedCuts` 对象相等。 -/
theorem nestedCuts_eq_of_map_marks {n : Nat} {a b : NestedCuts n}
    (h : a.rows.map CutChain.marks = b.rows.map CutChain.marks) : a = b := by
  cases a with | mk ra na =>
  cases b with | mk rb nb =>
  dsimp only at h
  have hrows : ra = rb := by
    clear na nb
    induction ra generalizing rb with
    | nil => cases rb with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
      cases rb with
      | nil => simp at h
      | cons y ys =>
        simp at h
        rw [cutChain_eq_of_marks h.1, ih ys h.2]
  subst hrows; rfl

/-- 固定基底、规则和方向策略时，切点相同蕴含 `LevelTower` 对象相等。 -/
theorem levelTower_eq_of_sameCuts {a b : LevelTower r dir base} (h : a.sameCuts b) : a = b := by
  cases a with | mk pa aa ra =>
  cases b with | mk pb ab rb =>
  have hp := nestedCuts_eq_of_map_marks h
  subst hp; rfl

/-- 固定基底、规则和方向策略时，切点相同蕴含主干 `LocalCanonicalDecomp` 子类型对象相等。 -/
theorem localCanonicalDecomp_eq_of_sameCuts {a b : LocalCanonicalDecomp r dir base}
    (h : a.val.sameCuts b.val) : a = b :=
  Subtype.ext (levelTower_eq_of_sameCuts h)

/-- 满足主干 `IsLocalCanonical` 的塔自动满足 `ValidDecomp`。 -/
theorem validDecomp_of_localCanonical (t : LevelTower r dir base) (h : IsLocalCanonical t = true) :
    ValidDecomp t = true := by
  unfold IsLocalCanonical at h
  unfold ValidDecomp
  cases hs : t.stages? with
  | none => simp [hs] at h
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [hs] at h
    obtain ⟨hrows, _⟩ := Bool.and_eq_true_iff.mp h
    apply List.all_eq_true.mpr
    intro entry hmem
    have hdet := List.all_eq_true.mp hrows entry hmem
    exact rank_valid r entry.2 entry.1.1.items hdet

/-- 零行塔：没有切点行，不做任何粗化。 -/
def emptyTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    LevelTower r dir base :=
  ⟨⟨[], by simp⟩, by simp, rfl⟩

/-- 零行塔恒为合法分解。 -/
theorem validDecomp_emptyTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    ValidDecomp (emptyTower r dir base) = true := by
  simp [emptyTower, ValidDecomp, LevelTower.stages?, LevelTower.cuts, realize]

/-- 当底层起点 0 无合法块尾时，零行塔合法且满足主干 `IsLocalCanonical`。 -/
theorem emptyTower_checks (h : r.ends 0 base.items [] 0 = []) :
    ValidDecomp (emptyTower r dir base) = true ∧ IsLocalCanonical (emptyTower r dir base) = true := by
  simp [emptyTower, ValidDecomp, IsLocalCanonical, LevelTower.stages?, LevelTower.cuts,
    realize, Stage.bottom, h]

/-- 当底层起点 0 无合法块尾时，零行塔是主干 `LocalCanonicalDecomp` 的唯一切点实现。 -/
theorem emptyTower_unique (h : r.ends 0 base.items [] 0 = []) :
    ∃ a : LocalCanonicalDecomp r dir base, a.val.cuts = [] ∧
      ∀ b : LocalCanonicalDecomp r dir base, b.val.cuts = [] := by
  let a := emptyTower r dir base
  have ha := emptyTower_checks (dir := dir) h
  exact ⟨⟨a, ha.1, ha.2⟩, rfl, fun b => sameCuts_of_localCanonical b.val a b.property.2 ha.2⟩

end ExtensionalityAndEmptyTower

section RuleDetAndMinThreeBase

variable {P : Type u} [LinearOrder P]

/-- 边界内有评分的候选必出现在 `r.ends` 中。 -/
theorem ranked_mem (r : BlockRule.{u}) {k p i j sc} {xs : List (Seg P)} (a : i < j)
    (b : j ≤ xs.length) (h : r.rank k xs p i j = some sc) :
    (j, sc) ∈ r.ends k xs p i :=
  List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), by simp [a, h]⟩

/-- 若任意两个占优块尾相等，则非空候选集恰有一个占优块尾。 -/
theorem det_at (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (p : List Nat) (i : Nat)
    (hu : ∀ j l, r.preferred k xs p i j = true → r.preferred k xs p i l = true → j = l)
    (hn : r.ends k xs p i ≠ []) :
    ((r.ends k xs p i).filter fun e => r.preferred k xs p i e.1).length = 1 := by
  let es := r.ends k xs p i
  let ws := es.filter fun e => r.preferred k xs p i e.1
  have sn : (es.map Prod.snd) ≠ [] := by simpa [es] using hn
  let mx := (es.map Prod.snd).max sn
  have hm : mx ∈ es.map Prod.snd := List.max_mem sn
  obtain ⟨⟨j, sc⟩, he, hsc⟩ := List.mem_map.mp hm
  change sc = mx at hsc
  obtain ⟨lo, hi, hr⟩ := mem_ends r k xs he
  have pref : r.preferred k xs p i j = true := by
    simp only [BlockRule.preferred, hr, lo, hi, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro e h
    exact decide_eq_true (hsc ▸ List.le_max_of_mem (List.mem_map_of_mem (f := Prod.snd) h))
  have non : (j, sc) ∈ ws := List.mem_filter.mpr ⟨he, pref⟩
  have ord : es.Pairwise (fun a b => a.1 < b.1) := by
    apply List.pairwise_filterMap.mpr
    apply List.pairwise_lt_range.imp
    intro a b lt v hv w hw
    split at hv <;> split at hw <;> simp_all
    obtain ⟨_, _, rfl⟩ := hv
    obtain ⟨_, _, rfl⟩ := hw
    exact lt
  have ow := ord.filter (fun e => r.preferred k xs p i e.1)
  change ws.Pairwise _ at ow
  change ws.length = 1
  cases ew : ws with
  | nil => simp [ew] at non
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b rest =>
      have ha : a ∈ ws := by simp [ew]
      have hb : b ∈ ws := by simp [ew]
      have eq := hu _ _ (List.mem_filter.mp ha).2 (List.mem_filter.mp hb).2
      rw [ew] at ow
      have lt := (List.pairwise_cons.mp ow).1 b (by simp)
      omega

/-- 展开 `BlockRule.preferred = true` 的评分、边界与最大性信息。 -/
theorem pref_info (r : BlockRule.{u}) {k xs p i j} (h : r.preferred (P := P) k xs p i j = true) :
    ∃ sc, r.rank k xs p i j = some sc ∧ i < j ∧ j ≤ xs.length ∧
      ∀ e ∈ r.ends k xs p i, e.2 ≤ sc := by
  unfold BlockRule.preferred at h
  split at h
  · contradiction
  · rename_i sc hr
    simp at h
    exact ⟨sc, hr, h.1.1, h.1.2, fun ⟨a, b⟩ => h.2 a b⟩

/-- 合法中枢窗口覆盖对应子区间，且长度至少为 3、终点不越界。 -/
theorem win_fields {xs : List (Seg P)} {s j} {z : Center P} (h : Center.window? xs s j = some z) :
    xs.extract s j = z.cover ∧ s + 3 ≤ j ∧ j ≤ xs.length := by
  unfold Center.window? at h
  split at h
  · contradiction
  · split at h
    · rename_i a b c tail he
      split at h
      · split at h
        · simp at h
          subst z
          have hl := congrArg List.length he
          simp [List.extract] at hl
          exact ⟨he, by omega, by omega⟩
        · contradiction
      · contradiction
    · contradiction

/-- 同一起点存在更长合法窗口时，较短窗口必被紧随其后的下一段所延伸。 -/
theorem before_longer {xs : List (Seg P)} {s j l} {a b : Center P} {v}
    (ha : Center.window? xs s j = some a) (hb : Center.window? xs s l = some b)
    (hj : j < l) (hv : xs[j]? = some v) : a.extendsWith v := by
  obtain ⟨ea, _, _⟩ := win_fields ha
  obtain ⟨eb, _, _⟩ := win_fields hb
  have pref : xs.extract s j <+: xs.extract s l := by
    simpa [List.extract] using List.take_prefix_take_left (l := xs.drop s) (show j - s ≤ l - s by omega)
  rw [ea, eb] at pref
  rcases pref with ⟨t, ht⟩
  simp [Center.cover] at ht
  obtain ⟨aa, bb, cc, _⟩ := ht
  have core : a.core = b.core := by cases a; cases b; simp_all [Center.core]
  have eq : (xs.extract s l)[j - s]? = some v := by
    simp [List.extract, show j - s < l - s by omega, show s + (j - s) = j by omega, hv]
  rw [eb] at eq
  obtain ⟨m, hm⟩ : ∃ m, j - s = m + 3 := ⟨j - s - 3, by omega⟩
  rw [hm] at eq
  simp [Center.cover] at eq
  rw [Center.extendsWith, core]
  exact b.extension v (List.mem_of_getElem? eq)

/-- 无上限规则满足规则级确定性（位于 `Type 0`）。 -/
theorem nocap_det : DeterministicRule noCapRule := by
  intro A _ k xs p i
  apply det_at
  intro j l h g
  obtain ⟨_, hr, _⟩ := pref_info _ h
  obtain ⟨_, hs, _⟩ := pref_info _ g
  change (if completesUncapped xs i j then _ else none) = some _ at hr
  change (if completesUncapped xs i l then _ else none) = some _ at hs
  split at hr <;> split at hs <;> try contradiction
  rename_i hj hl
  cases he : firstSeedFrom xs i with
  | none => simp [completesUncapped, he] at hj
  | some t =>
    simp only [completesUncapped, he, beq_iff_eq] at hj hl
    exact Option.some.inj (hj.symm.trans hl)

private theorem firstSeed_ge {xs : List (Seg P)} {i seed : Nat}
    (h : firstSeedFrom xs i = some seed) : i ≤ seed := by
  obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  omega

private theorem window_start {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : z.start = i := by
  unfold Center.window? at h
  repeat' (first | split at h | contradiction)
  simp at h
  subst z
  rfl

private theorem scan_minThree {A : Type} [LinearOrder A] {xs : List (Seg A)} {seed : Nat}
    {requireThird : Bool} {j : Nat} {tag : Bool}
    (h : firstBreakOrExpand? xs seed requireThird = some (j, tag)) :
    seed + 3 ≤ j := by
  unfold firstBreakOrExpand? at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next, _, h⟩ := Option.bind_eq_some_iff.mp h
  have hstart := window_start hz
  split at h
  · contradiction
  · obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨leave, _, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨back, _, hk⟩ := Option.bind_eq_some_iff.mp hk
    cases ed : back.dir.flip <;> simp only [ed] at hk <;>
      (split at hk
       · rename_i ht
         have hbound : z.start + 3 ≤ k :=
           of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
         rw [hstart] at hbound
         split at hk <;> (simp at hk; omega)
       · split at hk
         · rename_i he
           have hbound : z.start + 3 ≤ k :=
             of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
               (Bool.and_eq_true_iff.mp he).1).1).2
           rw [hstart] at hbound
           split at hk <;> (simp at hk; omega)
         · contradiction)

/-- 无上限规则满足三段下界 `MinThree`（位于 `Type 0`）。 -/
theorem nocap_minThree : MinThree noCapRule := by
  intro A _ k xs p i j sc h
  change (if completesUncapped xs i j then some 0 else none) = some sc at h
  split at h
  · rename_i completed
    cases he : firstSeedFrom xs i with
    | none => simp [completesUncapped, he] at completed
    | some seed =>
      simp only [completesUncapped, he, beq_iff_eq] at completed
      obtain ⟨⟨tail, tag⟩, ev, htail⟩ := Option.map_eq_some_iff.mp completed
      change tail = j at htail
      subst tail
      unfold firstOnlineBreakOrExpand? at ev
      obtain ⟨t, _, hit⟩ := List.exists_of_findSome?_eq_some ev
      exact Nat.le_trans (Nat.add_le_add_right (firstSeed_ge he) 3) (scan_minThree hit)
  · contradiction

/-- 若委托子规则满足规则级确定性，则任意目标深度的同级别规则亦满足规则级确定性。 -/
theorem sameLevel_det (d : Nat) (sub : BlockRule.{u}) (hs : DeterministicRule sub) :
    DeterministicRule (sameLevelRule d sub) := by
  intro A _ k xs p i
  by_cases hk : k < d
  · simpa only [BlockRule.ends, BlockRule.preferred, sameLevelRule, hk, ↓reduceIte] using hs k xs p i
  · apply det_at
    intro j l h g
    have bound (b : Nat) (q : (sameLevelRule d sub).preferred k xs p i b = true) : b = i + 3 := by
      obtain ⟨sc, hr, _⟩ := pref_info _ q
      simp [sameLevelRule, hk] at hr
      exact hr.1.1.2
    exact (bound _ h).trans (bound _ g).symm

/-- 若委托子规则满足三段下界，则任意目标深度的同级别规则亦满足三段下界。 -/
theorem sameLevel_minThree (d : Nat) (sub : BlockRule.{u}) (hs : MinThree sub) :
    MinThree (sameLevelRule d sub) := by
  intro A _ k xs p i j sc h
  by_cases hk : k < d
  · exact hs k xs p i j sc (by simpa only [sameLevelRule, hk, ↓reduceIte] using h)
  · simp [sameLevelRule, hk] at h
    omega

/-- 目标深度 0 的同级别规则不调用任何子规则，对任意子规则无条件满足规则级确定性。 -/
theorem sameLevel_zero_det (sub : BlockRule.{u}) :
    DeterministicRule (sameLevelRule 0 sub) := by
  intro A _ k xs p i
  apply det_at
  intro j l h g
  have bound (b : Nat) (q : (sameLevelRule 0 sub).preferred k xs p i b = true) : b = i + 3 := by
    obtain ⟨sc, hr, _⟩ := pref_info _ q
    simp [sameLevelRule] at hr
    exact hr.1.1.2
  exact (bound _ h).trans (bound _ g).symm

/-- 目标深度 0 的同级别规则不调用任何子规则，对任意子规则无条件满足三段下界。 -/
theorem sameLevel_zero_minThree (sub : BlockRule.{u}) :
    MinThree (sameLevelRule 0 sub) := by
  intro A _ k xs p i j sc h
  simp [sameLevelRule] at h
  omega

end RuleDetAndMinThreeBase

end Chan.Proofs.CanonicalTower
