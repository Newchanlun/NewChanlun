module

public import Chan.Defs.Center.Center
public import Chan.Defs.Alt.Zigzag

/-!
# #2296 语义裁定第 2 项的固定首对对照读法

本模块定义正式第三类事件 `Chan.Defs.Center.thirdAt` 之外的固定首对对照谓词
`fixedFirstPairThirdControl`（语义裁定文中简记为 `F1`），并证明两者之间的结构关系。
本模块位于未受锁的 `Chan.Audit.Separation` 审计道，不与 `Center.thirdAt` 互相兜底，
也不得被受锁模块导入。
-/

@[expose] public section

namespace Chan.Audit.Separation.CenterChoice

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order

section
universe u
variable {P : Type u} [LinearOrder P]

/-- 相邻两段存在时方向互异。 -/
def Alternating (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n+1]? = some b → a.dir ≠ b.dir

/-- 相邻两段存在时前段的 `zigEnd` 等于后段的 `zigStart`。 -/
def Joined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n+1]? = some b → a.zigEnd = b.zigStart

/-- 段 `s` 的相应端值域沿方向 `d` 严格越过中枢核边界。 -/
def crosses (z : Center P) (d : Dir) (s : Seg P) : Prop :=
  match d with
  | .up => z.core.hi < s.range.hi
  | .down => s.range.lo < z.core.lo

/-- `crosses` 的可判定性实例。 -/
instance (z : Center P) (d : Dir) (s : Seg P) : Decidable (crosses z d s) :=
  match d with
  | .up => inferInstanceAs (Decidable (z.core.hi < s.range.hi))
  | .down => inferInstanceAs (Decidable (s.range.lo < z.core.lo))

/-- 段 `s` 整段沿方向 `d` 严格位于中枢核外。 -/
def away (z : Center P) (d : Dir) (s : Seg P) : Prop :=
  match d with
  | .up => z.leavesUp s
  | .down => z.leavesDown s

/-- 中枢覆盖段列 `z.cover` 的最后一段。 -/
def lastCover (z : Center P) : Seg P :=
  z.cover.getLast (by simp [Center.cover])

/-- 依据末覆盖段是否满足 `crosses z d`，固定选择单个候选离开下标。 -/
def fixedIndex (z : Center P) (d : Dir) : Nat :=
  if crosses z d (lastCover z) then z.stop - 1 else z.stop

/-- 固定首对对照读法（#2296 语义裁定第 2 项记作 `F1`）。
同时检验时序下界 `z.start + 3 ≤ k`、候选下标等于 `fixedIndex z d`，以及纯几何条件 `z.thirdShapeAt d xs k`。
本定义仅供审计对照，不与 `Chan.Defs.Center.thirdAt` 互为回退。 -/
def fixedFirstPairThirdControl (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (z.start + 3 ≤ k) && (fixedIndex z d == k) && z.thirdShapeAt d xs k

/-- 将 `z.thirdShapeAt d xs k = true` 展开为覆盖匹配、离开与回试段存在性及几何条件。 -/
theorem geom_spec (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt d xs k = true ↔ xs.extract z.start z.stop = z.cover ∧
      ∃ l b, xs[k]? = some l ∧ xs[k+1]? = some b ∧
        (k+1 = z.stop ∨ k = z.stop ∧ away z d l) ∧
        crosses z d l ∧ b.dir = d.flip ∧ away z d b := by
  cases d <;> cases hl : xs[k]? <;> cases hb : xs[k+1]? <;>
    simp [Center.thirdShapeAt, hl, hb, crosses, away, Dir.flip]

/-- 任意中枢的覆盖右边界 `z.stop` 严格大于 0。 -/
theorem stop_pos (z : Center P) : 0 < z.stop := by
  simp [Center.stop, Center.cover]
  omega

/-- `z.stop - 1 + 1 = z.stop`。 -/
theorem stop_pred_add (z : Center P) : z.stop - 1 + 1 = z.stop := by
  have := stop_pos z
  omega

/-- `z.stop - 1` 与 `z.stop` 不相等。 -/
theorem pred_ne_stop (z : Center P) : z.stop - 1 ≠ z.stop := by
  have := stop_pos z
  omega

/-- `z.thirdShapeAt d xs k = true` 蕴含 `k = z.stop - 1` 或 `k = z.stop`。 -/
theorem geom_loc {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) :
    k = z.stop - 1 ∨ k = z.stop := by
  obtain ⟨_, _, _, _, _, hp, _⟩ := (geom_spec z d xs k).mp h
  rcases hp with h | ⟨h,_⟩
  · exact Or.inl (by omega)
  · exact Or.inr h

/-- `z.firstShapeIndex? d xs` 优先返回 `z.stop - 1`，其次返回 `z.stop`，否则返回 `none`。 -/
theorem firstShapeCases (z : Center P) (d : Dir) (xs : List (Seg P)) :
    z.firstShapeIndex? d xs =
      if z.thirdShapeAt d xs (z.stop - 1) then some (z.stop - 1)
      else if z.thirdShapeAt d xs z.stop then some z.stop else none := by
  cases hp : z.thirdShapeAt d xs (z.stop - 1) <;> cases hs : z.thirdShapeAt d xs z.stop <;>
    simp [Center.firstShapeIndex?, List.find?, hp, hs]

/-- `z.thirdAt d xs k = true` 当且仅当 `z.start + 3 ≤ k` 且 `z.firstShapeIndex? d xs = some k`。 -/
theorem F0_spec {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat} :
    z.thirdAt d xs k = true ↔ z.start + 3 ≤ k ∧ z.firstShapeIndex? d xs = some k := by
  simp [Center.thirdAt]

/-- `fixedFirstPairThirdControl z d xs k = true` 当且仅当同时满足时序下界、下标等于 `fixedIndex z d` 与纯几何条件。 -/
theorem F1_spec {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat} :
    fixedFirstPairThirdControl z d xs k = true ↔ z.start + 3 ≤ k ∧ fixedIndex z d = k ∧
      z.thirdShapeAt d xs k = true := by
  simp [fixedFirstPairThirdControl, and_assoc]

/-- `z.firstShapeIndex? d xs = some k` 蕴含 `z.thirdShapeAt d xs k = true`。 -/
theorem first_implies_geom {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.firstShapeIndex? d xs = some k) : z.thirdShapeAt d xs k = true := by
  rw [firstShapeCases] at h
  split at h
  · rename_i hp
    cases h
    exact hp
  · split at h
    · rename_i hs
      cases h
      exact hs
    · contradiction

/-- 在 `Alternating xs` 下，`z.stop - 1` 与 `z.stop` 两个候选位置的纯几何条件不能同时成立。 -/
theorem B1 (z : Center P) (d : Dir) (xs : List (Seg P)) (ha : Alternating xs) :
    ¬ (z.thirdShapeAt d xs (z.stop-1) = true ∧ z.thirdShapeAt d xs z.stop = true) := by
  rintro ⟨h₁,h₂⟩
  obtain ⟨_, _, b, _, hb, _, _, hdb, _⟩ := (geom_spec z d xs _).mp h₁
  obtain ⟨_, _, c, _, hc, _, _, hdc, _⟩ := (geom_spec z d xs _).mp h₂
  rw [stop_pred_add] at hb
  exact ha hb hc (hdb.trans hdc.symm)

/-- 在 `Alternating xs` 下，`z.thirdAt d xs k` 等于 `decide (z.start + 3 ≤ k) && z.thirdShapeAt d xs k`。 -/
theorem B2 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) (ha : Alternating xs) :
    z.thirdAt d xs k = (decide (z.start+3 ≤ k) && z.thirdShapeAt d xs k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [F0_spec, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun ⟨ht,h⟩ => ⟨ht,first_implies_geom h⟩
  · rintro ⟨ht,hg⟩
    refine ⟨ht,?_⟩
    rcases geom_loc hg with hk | hk
    · subst k
      simp [firstShapeCases,hg]
    · subst k
      have hn : z.thirdShapeAt d xs (z.stop-1) = false := by
        cases hp : z.thirdShapeAt d xs (z.stop-1)
        · rfl
        · exact False.elim (B1 z d xs ha ⟨hp,hg⟩)
      simp [firstShapeCases,hn,hg]

/-- `i ≤ k` 且 `k < j` 时，切片 `xs.extract i j` 在偏移 `k - i` 处的元素等于 `xs[k]?`。 -/
theorem extract_get {xs : List (Seg P)} {i j k : Nat} (hi : i ≤ k) (hj : k < j) :
    (xs.extract i j)[k-i]? = xs[k]? := by
  rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  congr 1
  omega

/-- 当 `xs.extract z.start z.stop = z.cover` 时，`xs[z.stop - 1]? = some (lastCover z)`。 -/
theorem lastCover_at {z : Center P} {xs : List (Seg P)}
    (h : xs.extract z.start z.stop = z.cover) :
    xs[z.stop-1]? = some (lastCover z) := by
  have hi : z.start ≤ z.stop-1 := by simp [Center.stop, Center.cover]
  have hj : z.stop-1 < z.stop := by have := stop_pos z; omega
  have he : z.stop-1-z.start = z.cover.length-1 := by
    unfold Center.stop
    omega
  rw [← extract_get hi hj, h, he, ← List.getLast?_eq_getElem?]
  exact List.getLast?_eq_some_getLast (by simp [Center.cover])

/-- 中枢覆盖段列 `z.cover` 的任意成员满足 `s.range.lo ≤ z.core.hi ∧ z.core.lo ≤ s.range.hi`。 -/
theorem coreBounds_of_mem {z : Center P} {s : Seg P} (h : s ∈ z.cover) :
    s.range.lo ≤ z.core.hi ∧ z.core.lo ≤ s.range.hi := by
  have hz := z.core.ordered
  simp only [Center.cover, List.mem_cons] at h
  rcases h with rfl | rfl | rfl | hm
  · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz,
      le_trans hz (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  · exact ⟨le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz,
      le_trans hz (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  · exact ⟨le_trans (le_max_right _ _) hz, le_trans hz (min_le_right _ _)⟩
  · have hx := z.extension s hm
    exact ⟨le_trans (le_max_right _ _) (le_trans hx (min_le_left _ _)),
      le_trans (le_max_left _ _) (le_trans hx (min_le_right _ _))⟩

/-- 在 `Alternating xs` 与 `Joined xs` 下，右候选位置 `z.stop` 的纯几何条件恒为假。 -/
theorem geomStop_impossible (z : Center P) (d : Dir) (xs : List (Seg P))
    (ha : Alternating xs) (hj : Joined xs) : z.thirdShapeAt d xs z.stop = false := by
  cases hg : z.thirdShapeAt d xs z.stop
  · rfl
  · exfalso
    obtain ⟨hc,l,b,hl,hb,hpos,_,hback,_⟩ := (geom_spec z d xs _).mp hg
    have hout : away z d l := by
      rcases hpos with hp | ⟨_,hp⟩
      · omega
      · exact hp
    have hlast := lastCover_at hc
    have hl' : xs[(z.stop-1)+1]? = some l := by rw [stop_pred_add]; exact hl
    have hne := ha hlast hl'
    have hr := ha hl hb
    have hseam := hj hlast hl'
    have hcore := coreBounds_of_mem (z := z) (s := lastCover z)
      (List.getLast_mem (by simp [Center.cover]))
    cases d with
    | up =>
      have hld : l.dir = .up := by
        simp only [Dir.flip] at hback
        rw [hback] at hr
        cases hd : l.dir <;> simp_all
      have hpd : (lastCover z).dir = .down := by
        rw [hld] at hne
        cases hp : (lastCover z).dir <;> simp_all
      simp only [Seg.zigEnd, Seg.zigStart, hpd, hld] at hseam
      change z.core.hi < l.range.lo at hout
      exact (not_lt_of_ge hcore.1) (hseam ▸ hout)
    | down =>
      have hld : l.dir = .down := by
        simp only [Dir.flip] at hback
        rw [hback] at hr
        cases hd : l.dir <;> simp_all
      have hpd : (lastCover z).dir = .up := by
        rw [hld] at hne
        cases hp : (lastCover z).dir <;> simp_all
      simp only [Seg.zigEnd, Seg.zigStart, hpd, hld] at hseam
      change l.range.hi < z.core.lo at hout
      exact (not_lt_of_ge hcore.2) (hseam ▸ hout)

/-- 若左候选位置 `z.stop - 1` 满足纯几何条件，则 `fixedIndex z d = z.stop - 1`。 -/
theorem geomPred_fixed {z : Center P} {d : Dir} {xs : List (Seg P)}
    (h : z.thirdShapeAt d xs (z.stop-1) = true) : fixedIndex z d = z.stop-1 := by
  obtain ⟨hc,l,_,hl,_,_,hcross,_⟩ := (geom_spec z d xs _).mp h
  have hlast := lastCover_at hc
  rw [hl] at hlast
  cases hlast
  exact ite_eq_left hcross

/-- 在 `Alternating xs` 与 `Joined xs` 下，`fixedFirstPairThirdControl` 与 `Center.thirdAt` 逐点相等。 -/
theorem B3 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (ha : Alternating xs) (hj : Joined xs) :
    fixedFirstPairThirdControl z d xs k = z.thirdAt d xs k := by
  rw [B2 z d xs k ha]
  apply Bool.eq_iff_iff.mpr
  simp only [F1_spec, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun ⟨ht,_,hg⟩ => ⟨ht,hg⟩
  · rintro ⟨ht,hg⟩
    refine ⟨ht,?_,hg⟩
    rcases geom_loc hg with rfl | rfl
    · exact geomPred_fixed hg
    · rw [geomStop_impossible z d xs ha hj] at hg
      contradiction

/-- `z.thirdAt d xs k = true` 蕴含 `z.start + 3 ≤ k` 且 `5 ≤ k + 2 - z.start`。 -/
theorem S1_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) : z.start+3 ≤ k ∧ 5 ≤ k+2-z.start := by
  have ht := (F0_spec.mp h).1
  omega

/-- `fixedFirstPairThirdControl z d xs k = true` 蕴含 `z.start + 3 ≤ k` 且 `5 ≤ k + 2 - z.start`。 -/
theorem S1_F1 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : fixedFirstPairThirdControl z d xs k = true) : z.start+3 ≤ k ∧ 5 ≤ k+2-z.start := by
  have ht := (F1_spec.mp h).1
  omega

/-- `z.thirdAt d xs k = true` 蕴含该下标唯一为真，且候选列表 `[z.stop - 1, z.stop]` 中更小下标的纯几何条件为假。 -/
theorem S2_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) :
    (∀ j, z.thirdAt d xs j = true → j = k) ∧
    (∀ j ∈ [z.stop-1,z.stop], j < k → z.thirdShapeAt d xs j = false) := by
  have he := (F0_spec.mp h).2
  refine ⟨fun j hj => Option.some.inj ((F0_spec.mp hj).2.symm.trans he), ?_⟩
  intro j _ hj
  cases hg : z.thirdShapeAt d xs j
  · rfl
  · exfalso
    rcases geom_loc hg with rfl | rfl
    · rw [firstShapeCases, ite_eq_left hg] at he
      have hk := Option.some.inj he
      omega
    · rcases geom_loc (first_implies_geom he) with hk | hk <;> omega

/-- `fixedFirstPairThirdControl z d xs k = true` 蕴含该下标唯一为真，且候选列表 `[z.stop - 1, z.stop]` 中更小下标的纯几何条件为假。 -/
theorem S2_F1 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : fixedFirstPairThirdControl z d xs k = true) :
    (∀ j, fixedFirstPairThirdControl z d xs j = true → j = k) ∧
    (∀ j ∈ [z.stop-1,z.stop], j < k → z.thirdShapeAt d xs j = false) := by
  have he := (F1_spec.mp h).2.1
  refine ⟨fun j hj => (F1_spec.mp hj).2.1.symm.trans he, ?_⟩
  intro j _ hj
  cases hg : z.thirdShapeAt d xs j
  · rfl
  · exfalso
    rcases geom_loc hg with hk | hk
    · subst j
      have he' := geomPred_fixed hg
      omega
    · rcases geom_loc (F1_spec.mp h).2.2 with h' | h' <;> omega

/-- 满足 `away z d b` 的段与中枢核区间无重叠。 -/
theorem away_disjoint {z : Center P} {d : Dir} {b : Seg P} (h : away z d b) :
    ¬ overlaps z.core b.range := by
  intro ho
  cases d with
  | up =>
    exact (not_lt_of_ge (le_trans (le_max_right _ _) (le_trans ho (min_le_left _ _)))) h
  | down =>
    exact (not_lt_of_ge (le_trans (le_max_left _ _) (le_trans ho (min_le_right _ _)))) h

/-- `z.thirdShapeAt d xs k = true` 蕴含位置 `k + 1` 存在不与中枢核重叠的回试段。 -/
theorem geom_back {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) :
    ∃ b, xs[k+1]? = some b ∧ ¬ overlaps z.core b.range := by
  obtain ⟨_,_,b,_,hb,_,_,_,hu⟩ := (geom_spec z d xs k).mp h
  exact ⟨b,hb,away_disjoint hu⟩

/-- `z.thirdAt d xs k = true` 蕴含位置 `k + 1` 存在不与中枢核重叠的回试段。 -/
theorem S3_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) : ∃ b, xs[k+1]? = some b ∧ ¬ overlaps z.core b.range :=
  geom_back (first_implies_geom (F0_spec.mp h).2)

/-- `fixedFirstPairThirdControl z d xs k = true` 蕴含位置 `k + 1` 存在不与中枢核重叠的回试段。 -/
theorem S3_F1 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : fixedFirstPairThirdControl z d xs k = true) :
    ∃ b, xs[k+1]? = some b ∧ ¬ overlaps z.core b.range :=
  geom_back (F1_spec.mp h).2.2

/-- 对任意输入（不要求交替或共端），`fixedFirstPairThirdControl z d xs k = true` 蕴含 `z.thirdAt d xs k = true`。 -/
theorem fixed_implies_first (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : fixedFirstPairThirdControl z d xs k = true) : z.thirdAt d xs k = true := by
  have ht := (F1_spec.mp h).1
  have hg := (F1_spec.mp h).2.2
  refine F0_spec.mpr ⟨ht,?_⟩
  rcases geom_loc hg with hk | hk
  · subst k
    simp [firstShapeCases,hg]
  · subst k
    have hj := stop_pos z
    have hno := (S2_F1 z d xs z.stop h).2 (z.stop-1) (by simp) (by omega)
    simp [firstShapeCases,hno,hg]

/-- 若 `fixedFirstPairThirdControl z d xs k` 与 `z.thirdAt d xs k` 不相等，则输入段列长度至少为 5。 -/
theorem diff_requires_five (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : fixedFirstPairThirdControl z d xs k ≠ z.thirdAt d xs k) : 5 ≤ xs.length := by
  have hn : z.thirdAt d xs k = true := by
    cases hf : z.thirdAt d xs k with
    | true => rfl
    | false =>
      cases h' : fixedFirstPairThirdControl z d xs k with
      | false => exact False.elim (h (h'.trans hf.symm))
      | true => rw [fixed_implies_first z d xs k h'] at hf; contradiction
  have ht := (S1_F0 z d xs k hn).1
  obtain ⟨_,hb,_⟩ := S3_F0 z d xs k hn
  have hlen := (List.getElem?_eq_some_iff.mp hb).1
  omega

end

/-- 全称待否证命题：仅在 `Alternating xs` 下，对任意线性序类型 `P`、中枢、方向、段列与下标都有
`fixedFirstPairThirdControl z d xs k = z.thirdAt d xs k`。其 `v = 0` 实例在 `ChanTest.Fm10bChoiceCases.B4Counter` 中被否证。 -/
def B4Claim.{v} : Prop :=
  ∀ (P : Type v) [LinearOrder P], ∀ (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat),
    Alternating xs → fixedFirstPairThirdControl z d xs k = z.thirdAt d xs k

end Chan.Audit.Separation.CenterChoice
