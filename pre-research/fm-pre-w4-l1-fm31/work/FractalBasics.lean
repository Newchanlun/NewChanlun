module

public import Chan.Defs.Base.Fractal
public import Chan.Defs.Path.History
import Chan.Proofs.HistoryBasics
import Chan.Proofs.KlineBasics
import Chan.Proofs.PenInvariantsBase

namespace Chan.Proofs.FractalBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-- 四个方向形状由相邻两步的高、低端点严格升降给出，不约束首尾两根。 -/
abbrev tripleShape (a b c : Bar P) : TripleKind → Prop
  | .rising => a.strictUp b ∧ b.strictUp c
  | .falling => a.strictDown b ∧ b.strictDown c
  | .top => a.strictUp b ∧ b.strictDown c
  | .bottom => a.strictDown b ∧ b.strictUp c

/-- 按合并 K 线下标找以该位置为中心的首个分型。未出现时返回无值。 -/
def fm31MergedCenterAt (h : History (MergedBar P)) (i : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h).find? fun f => f.center == i

/-- 是否有分型以指定合并 K 线下标为中心。 -/
def fm31MergedHasCenterAt (h : History (MergedBar P)) (i : Nat) : Bool :=
  (fm31MergedCenterAt h i).isSome

/-- 指定合并中心下标处的分型种类。 -/
def fm31MergedKindAt (h : History (MergedBar P)) (i : Nat) : Option FractalKind :=
  (fm31MergedCenterAt h i).map LocalFractal.kind

/-- 指定合并中心下标处的极值价格，不读取极值的原始下标。 -/
def fm31MergedExtremeAt (h : History (MergedBar P)) (i : Nat) : Option P :=
  (fm31MergedCenterAt h i).map LocalFractal.extreme

/-- 统计合并中心下标不晚于 `i` 的局部分型总数。 -/
def fm31MergedCountUpTo (h : History (MergedBar P)) (i : Nat) : Nat :=
  ((scanLocalFractals h).filter fun f => decide (f.center ≤ i)).length

/-- 输入是原始 K 线，归并并扫描后按中心合并项的原始来源末端 `i` 查找局部分型。 -/
def fm31RawSettledCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h)).find? fun f => f.middle.source.last == i

/-- 原始 K 线历史上，是否存在中心合并项恰在原始下标 `i` 结束的局部分型。 -/
def fm31RawSettledHasCenterAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Bool :=
  (fm31RawSettledCenterAtEnd p h i).isSome

/-- 原始 K 线历史上，中心合并项恰在原始下标 `i` 结束的局部分型种类。 -/
def fm31RawSettledKindAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option FractalKind :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.kind

/-- 原始 K 线历史上，中心合并项恰在原始下标 `i` 结束的局部分型极值价格。 -/
def fm31RawSettledExtremeAtEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option P :=
  (fm31RawSettledCenterAtEnd p h i).map LocalFractal.extreme

/-- 按分型输出序号读取整个分型，未出现时返回无值。 -/
def fm31MergedOutputAt (h : History (MergedBar P)) (j : Nat) : Option (LocalFractal P) :=
  (scanLocalFractals h)[j]?

/-- 输入是原始 K 线，归并后按分型输出序号读整个分型。 -/
def fm31RawOutputAt (p : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (LocalFractal P) :=
  fm31MergedOutputAt (klineNormalize p h) j

/-- 原始 K 线历史上，统计中心合并项原始来源末端不晚于 `i` 的局部分型总数。 -/
def fm31RawSettledCountUpToEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) : Nat :=
  ((scanLocalFractals (klineNormalize p h)).filter fun f =>
    decide (f.middle.source.last ≤ i)).length

/-- 去掉当前归并输出的末项再扫描，按右根合并项的原始来源末端 `i` 读取完整局部分型。 -/
def fm31RawSettledFractalAtRightEnd (p : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (LocalFractal P) :=
  (scanLocalFractals (klineNormalize p h).dropLast).find? fun f => f.right.source.last == i

end

private theorem strictUp_not_strictDown {a b : Bar P} (h : a.strictUp b) : ¬ a.strictDown b :=
  fun hd => lt_asymm h.1 hd.1

private theorem scanFractalsFrom_append_tail_ge (i : Nat) (xs ys : List (MergedBar P)) :
    ∃ tail : List (LocalFractal P),
      scanFractalsFrom i (xs ++ ys) = scanFractalsFrom i xs ++ tail ∧
      ∀ f ∈ tail, i + xs.length ≤ f.first + 2 := by
  match xs with
  | [] =>
    refine ⟨scanFractalsFrom i ys, by simp [scanFractalsFrom], fun f hf => ?_⟩
    have hge : i ≤ f.first := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i _).2 f hf |>.1
    simp only [List.length_nil]; omega
  | [a] =>
    refine ⟨scanFractalsFrom i (a :: ys), by simp [scanFractalsFrom], fun f hf => ?_⟩
    have hge : i ≤ f.first := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i _).2 f hf |>.1
    simp only [List.length_singleton]; omega
  | [a, b] =>
    refine ⟨scanFractalsFrom i (a :: b :: ys), by simp [scanFractalsFrom], fun f hf => ?_⟩
    have hge : i ≤ f.first := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i _).2 f hf |>.1
    simp only [List.length_cons, List.length_nil]; omega
  | a :: b :: c :: rest =>
    obtain ⟨tail, htail_eq, htail_ge⟩ := scanFractalsFrom_append_tail_ge (i + 1) (b :: c :: rest) ys
    simp only [List.cons_append] at htail_eq
    refine ⟨tail, ?_, ?_⟩
    · simp only [List.cons_append, scanFractalsFrom]
      split
      · simp only [htail_eq, List.cons_append]
      · simp only [htail_eq, List.cons_append]
      · exact htail_eq
    · intro f hf
      have hge := htail_ge f hf
      simp only [List.length_cons] at hge ⊢
      omega
termination_by xs.length

private theorem scanLocalFractals_append_tail_ge (xs ys : History (MergedBar P)) :
    ∃ tail : List (LocalFractal P),
      scanLocalFractals (xs ++ ys) = scanLocalFractals xs ++ tail ∧
      ∀ f ∈ tail, xs.length ≤ f.first + 2 := by
  simpa [scanLocalFractals] using scanFractalsFrom_append_tail_ge 0 xs ys

private theorem klineNormalize_dropLast_snoc_cases (p : InitIncludePolicy) (xs : History (Bar P))
    (b : Bar P) :
    (klineNormalize p (xs ++ [b])).dropLast = (klineNormalize p xs).dropLast ∨
      ∃ a, (klineNormalize p xs).getLast? = some a ∧
        a.source.last + 1 = xs.length ∧
        (klineNormalize p (xs ++ [b])).dropLast = (klineNormalize p xs).dropLast ++ [a] := by
  open Chan.Proofs.KlineBasics in
  cases xs with
  | nil =>
    left
    rfl
  | cons x rest =>
    set L := klineNormalize p (x :: rest)
    have hL_ne : L ≠ [] := fun hnil => by
      have := (klineNormalize_eq_nil_iff p (x :: rest)).mp hnil
      cases this
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha
        exact Option.some.inj ha
      rw [← hlast]
      exact (List.dropLast_append_getLast hL_ne).symm
    by_cases hinc : hasInclusion a.range b
    · left
      have hsnoc := klineNormalize_snoc_of_inclusion p (x :: rest) b a ha hinc
      rw [hsnoc]
      simp [L]
    · right
      have hsnoc := klineNormalize_snoc_of_not_inclusion p (x :: rest) b a ha hinc
      have hsrc := klineNormalize_getLast_source p (x :: rest) a ha
      refine ⟨a, ha, hsrc, ?_⟩
      rw [hsnoc, List.dropLast_concat]
      exact hL_eq

private theorem klineNormalize_dropLast_append_tail_ge (p : InitIncludePolicy)
    (xs ys : History (Bar P)) :
    ∃ tail : List (MergedBar P),
      (klineNormalize p (xs ++ ys)).dropLast = (klineNormalize p xs).dropLast ++ tail ∧
      ∀ m ∈ tail, xs.length ≤ m.source.last + 1 := by
  induction ys generalizing xs with
  | nil =>
    exact ⟨[], by simp, fun m hm => by cases hm⟩
  | cons b bs ih =>
    have happ : xs ++ b :: bs = (xs ++ [b]) ++ bs := by simp [List.append_assoc]
    rw [happ]
    obtain ⟨tail, htail_eq, htail_ge⟩ := ih (xs ++ [b])
    rcases klineNormalize_dropLast_snoc_cases p xs b with hsame | ⟨a, _, ha_last, hpush⟩
    · refine ⟨tail, ?_, ?_⟩
      · rw [htail_eq, hsame]
      · intro m hm
        have hge := htail_ge m hm
        simp only [List.length_append, List.length_singleton] at hge
        omega
    · refine ⟨a :: tail, ?_, ?_⟩
      · rw [htail_eq, hpush, List.append_assoc]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · have hge := htail_ge m hm'
          simp only [List.length_append, List.length_singleton] at hge
          omega

public section

/-- 分类器返回某种形状，当且仅当满足该形状的两步严格方向判据。 -/
theorem fm31_classifyTriple_eq_some_iff_shape (a b c : Bar P) (kind : TripleKind) :
    classifyTriple a b c = some kind ↔ tripleShape a b c kind := by
  constructor
  · intro h
    unfold classifyTriple at h
    split_ifs at h
    all_goals cases h; exact ⟨‹_›, ‹_›⟩
  · intro h
    unfold classifyTriple
    cases kind with
    | rising =>
      rcases h with ⟨hab, hbc⟩
      split_ifs; rfl
    | top =>
      rcases h with ⟨hab, hbc⟩
      have hnbcu : ¬ b.strictUp c := fun hu => strictUp_not_strictDown hu hbc
      split_ifs; rfl
    | falling =>
      rcases h with ⟨hab, hbc⟩
      have hnabu : ¬ a.strictUp b := fun hu => strictUp_not_strictDown hu hab
      split_ifs; rfl
    | bottom =>
      rcases h with ⟨hab, hbc⟩
      have hnabu : ¬ a.strictUp b := fun hu => strictUp_not_strictDown hu hab
      have hnbcd : ¬ b.strictDown c := strictUp_not_strictDown hbc
      split_ifs; rfl

/-- 相邻两对均无包含时，四种方向形状恰有一种成立。首尾无包含不是前提。 -/
theorem fm31_classifyTriple_adjacent_unique_shape (a b c : Bar P)
    (_hab : ¬ hasInclusion a b) (_hbc : ¬ hasInclusion b c) :
    ∃ kind, tripleShape a b c kind ∧
      ∀ other, tripleShape a b c other → other = kind := by
  have huniq : ∀ k1 k2, tripleShape a b c k1 → tripleShape a b c k2 → k2 = k1 := by
    intro k1 k2 h1 h2
    have e1 := (fm31_classifyTriple_eq_some_iff_shape a b c k1).mpr h1
    have e2 := (fm31_classifyTriple_eq_some_iff_shape a b c k2).mpr h2
    exact Option.some.inj (e2.symm.trans e1)
  rcases (Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict a b).mp _hab with habu | habd <;>
    rcases (Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict b c).mp _hbc with hbcu | hbcd
  · exact ⟨.rising, ⟨habu, hbcu⟩, fun other ho => huniq .rising other ⟨habu, hbcu⟩ ho⟩
  · exact ⟨.top, ⟨habu, hbcd⟩, fun other ho => huniq .top other ⟨habu, hbcd⟩ ho⟩
  · exact ⟨.bottom, ⟨habd, hbcu⟩, fun other ho => huniq .bottom other ⟨habd, hbcu⟩ ho⟩
  · exact ⟨.falling, ⟨habd, hbcd⟩, fun other ho => huniq .falling other ⟨habd, hbcd⟩ ho⟩

/-- 顶分型的极值价格是三根价格包络的上端，底分型的极值价格是下端。 -/
theorem fm31_localFractal_extreme_eq_endpoint (f : LocalFractal P) :
    f.extreme = (match f.kind with | .top => f.range.hi | .bottom => f.range.lo) := by
  cases hk : f.kind with
  | top =>
    have hshape := f.shape
    rw [hk] at hshape
    obtain ⟨hlm, hmr⟩ := (fm31_classifyTriple_eq_some_iff_shape _ _ _ .top).mp hshape
    simp only [LocalFractal.extreme, LocalFractal.range, hullInterval, hk, List.foldl_cons,
      List.foldl_nil]
    rw [max_eq_left (le_of_lt hlm.2), max_eq_left (le_of_lt hmr.2)]
  | bottom =>
    have hshape := f.shape
    rw [hk] at hshape
    obtain ⟨hlm, hmr⟩ := (fm31_classifyTriple_eq_some_iff_shape _ _ _ .bottom).mp hshape
    simp only [LocalFractal.extreme, LocalFractal.range, hullInterval, hk, List.foldl_cons,
      List.foldl_nil]
    rw [min_eq_left (le_of_lt hlm.1), min_eq_left (le_of_lt hmr.1)]

/-- 任意合法局部分型的极值价格位于三根价格包络的闭区间内，包括扫描输出。 -/
theorem fm31_localFractal_extreme_in_range (f : LocalFractal P) :
    f.range.lo ≤ f.extreme ∧ f.extreme ≤ f.range.hi := by
  rw [fm31_localFractal_extreme_eq_endpoint f]
  cases f.kind with
  | top => exact ⟨f.range.ordered, le_refl _⟩
  | bottom => exact ⟨le_refl _, f.range.ordered⟩

/-- 合并 K 线历史上，已有分型列表是任意延拓后分型列表的前缀。 -/
theorem fm31_merged_scan_append_prefix (xs ys : History (MergedBar P)) :
    scanLocalFractals xs <+: scanLocalFractals (xs ++ ys) := by
  obtain ⟨tail, htail_eq, _⟩ := scanLocalFractals_append_tail_ge xs ys
  exact ⟨tail, htail_eq.symm⟩

/-- 合并 K 线历史上，已产出的第 `j` 个局部分型在任意延拓中保持同一输出下标与全部字段。 -/
theorem fm31_merged_output_append (xs ys : History (MergedBar P))
    (j : Nat) (f : LocalFractal P)
    (_hf : (scanLocalFractals xs)[j]? = some f) :
    (scanLocalFractals (xs ++ ys))[j]? = some f := by
  obtain ⟨tail, htail_eq, _⟩ := scanLocalFractals_append_tail_ge xs ys
  have hj : j < (scanLocalFractals xs).length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at _hf
    cases _hf
  rw [htail_eq, List.getElem?_append_left hj, _hf]

/-- 合并历史到达位置 `i` 的后一根后，以 `i` 为中心的完整分型对象与完整历史相同。 -/
theorem fm31_merged_center_causal_one :
    DelayedCausal (fm31MergedCenterAt (P := P)) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨tail, htail_eq, htail_ge⟩ := scanLocalFractals_append_tail_ge xs ys
  have htail_none : tail.find? (fun f => f.center == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hge := htail_ge f hf
    simp only [LocalFractal.center, beq_iff_eq]
    omega
  unfold fm31MergedCenterAt
  rw [← hxy, htail_eq, List.find?_append, htail_none, Option.or_none]

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对中心是否存在的读数相同。 -/
theorem fm31_merged_hasCenter_causal_one :
    DelayedCausal (fm31MergedHasCenterAt (P := P)) 1 := by
  intro h i hi
  exact congrArg Option.isSome (fm31_merged_center_causal_one h i hi)

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对分型种类的读数相同。 -/
theorem fm31_merged_kind_causal_one :
    DelayedCausal (fm31MergedKindAt (P := P)) 1 := by
  intro h i hi
  exact congrArg (Option.map LocalFractal.kind) (fm31_merged_center_causal_one h i hi)

/-- 合并历史到达位置 i 的后一根后，截短与完整历史对极值价格的读数相同。 -/
theorem fm31_merged_extreme_causal_one :
    DelayedCausal (fm31MergedExtremeAt (P := P)) 1 := by
  intro h i hi
  exact congrArg (Option.map LocalFractal.extreme) (fm31_merged_center_causal_one h i hi)

/-- 合并历史到达位置 `i` 的后一根后，中心不晚于 `i` 的累计分型数与完整历史相同。 -/
theorem fm31_merged_countUpTo_causal_one :
    DelayedCausal (fm31MergedCountUpTo (P := P)) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨tail, htail_eq, htail_ge⟩ := scanLocalFractals_append_tail_ge xs ys
  have htail_nil : tail.filter (fun f => decide (f.center ≤ i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf hle
    have hge := htail_ge f hf
    have hle' : f.first + 1 ≤ i := of_decide_eq_true hle
    omega
  unfold fm31MergedCountUpTo
  rw [← hxy, htail_eq, List.filter_append, htail_nil, List.append_nil]

/-- 任一初始方向下，去掉未落定末项后扫描得到的已落定分型列表在任意延拓中作为前缀保持不变。 -/
theorem fm31_raw_settled_scan_append_prefix (p : InitIncludePolicy)
    (xs ys : History (Bar P)) :
    scanLocalFractals (klineNormalize p xs).dropLast <+:
      scanLocalFractals (klineNormalize p (xs ++ ys)).dropLast := by
  obtain ⟨tail, htail_eq, _⟩ := klineNormalize_dropLast_append_tail_ge p xs ys
  rw [htail_eq]
  exact fm31_merged_scan_append_prefix (klineNormalize p xs).dropLast tail

/-- 任一初始方向下，右根来源末端 `i` 后已有一根时，已落定完整分型对象与全历史相同。 -/
theorem fm31_raw_settled_fractal_at_rightEnd_causal_one (p : InitIncludePolicy) :
    DelayedCausal (fm31RawSettledFractalAtRightEnd (P := P) p) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨mTail, hmTail_eq, hmTail_ge⟩ := klineNormalize_dropLast_append_tail_ge p xs ys
  set L1 := (klineNormalize p xs).dropLast
  set L2 := (klineNormalize p h).dropLast
  have hL2 : L2 = L1 ++ mTail := by
    simpa only [L1, L2, hxy] using hmTail_eq
  obtain ⟨fTail, hfTail_eq, hfTail_ge⟩ := scanLocalFractals_append_tail_ge L1 mTail
  have hscan : scanLocalFractals L2 = scanLocalFractals L1 ++ fTail := by
    rw [hL2, hfTail_eq]
  have hfTail_none : fTail.find? (fun f => f.right.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro f hf
    have hf_mem : f ∈ scanLocalFractals L2 := by
      rw [hscan]
      exact List.mem_append_right _ hf
    have hright_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? L2 hf_mem).2.2
    have hge_idx : L1.length ≤ f.first + 2 := hfTail_ge f hf
    rw [hL2, List.getElem?_append_right hge_idx] at hright_get
    have hright_mem : f.right ∈ mTail := List.mem_of_getElem? hright_get
    have hlast_ge := hmTail_ge f.right hright_mem
    simp only [beq_iff_eq]
    omega
  unfold fm31RawSettledFractalAtRightEnd
  change (scanLocalFractals L1).find? _ = (scanLocalFractals L2).find? _
  rw [hscan, List.find?_append, hfTail_none, Option.or_none]

end

end Chan.Proofs.FractalBasics
