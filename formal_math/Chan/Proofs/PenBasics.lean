module

public import Chan.Defs.Base.Pen
public import Chan.Defs.Path.History
import Chan.Proofs.FractalBasics
import Chan.Proofs.HistoryBasics
import Chan.Proofs.KlineBasics
import Chan.Proofs.PenBridge
import Chan.Proofs.PenInvariantsBase
import Chan.Proofs.PenInvariantsDecomp
import Chan.Proofs.PenInvariantsUniqueness

namespace Chan.Proofs.PenBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-! ## 辅助定义：价格序链与笔读数 -/

/-- 价格类型中存在四个严格递增的值，用于构造满足分型区间不相交条件的笔见证。 -/
def fm32HasFourOrdered (P : Type*) [LinearOrder P] : Prop :=
  ∃ p₀ p₁ p₂ p₃ : P, p₀ < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃

/-- 价格类型中存在六个严格递增的值，用于构造任意规则下跨任意步数抹除已成笔的见证。 -/
def fm32HasSixOrdered (P : Type*) [LinearOrder P] : Prop :=
  ∃ p₀ p₁ p₂ p₃ p₄ p₅ : P, p₀ < p₁ ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ p₄ < p₅

/-- 合并 K 线历史的全相邻成笔条件：整列无包含，且扫描得到的局部分型相邻两两满足 `ValidPenPair`。 -/
abbrev fm32AllAdjValid (r : PenRule) (h : History (MergedBar P)) : Prop :=
  IsInclusionFree h ∧ (scanLocalFractals h).IsChain (ValidPenPair r h)

/-- 原始 K 线历史经归并后的全相邻成笔条件：归并结果的局部分型相邻两两满足 `ValidPenPair`。 -/
abbrev fm32RawAllAdjValid (policy : InitIncludePolicy) (r : PenRule) (h : History (Bar P)) : Prop :=
  (scanLocalFractals (klineNormalize policy h)).IsChain (ValidPenPair r (klineNormalize policy h))

/-- 原始 K 线历史经归并并去掉末项后的全相邻成笔条件。 -/
abbrev fm32RawSettledAllAdjValid (policy : InitIncludePolicy) (r : PenRule)
    (h : History (Bar P)) : Prop :=
  (scanLocalFractals (klineNormalize policy h).dropLast).IsChain
    (ValidPenPair r (klineNormalize policy h).dropLast)

/-- 合并 K 线历史上的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32MergedPenAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P)) (j : Nat) :
    Option (Pen P) :=
  (parsePens r h tie)[j]?

/-- 合并 K 线历史上去掉末一笔后的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32MergedSettledPenAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (j : Nat) : Option (Pen P) :=
  (parsePens r h tie).dropLast[j]?

/-- 原始 K 线历史经归并解析后的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32RawPenAt (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (j : Nat) : Option (Pen P) :=
  fm32MergedPenAt r tie (klineNormalize policy h) j

/-- 原始 K 线历史经归并解析并去掉末一笔后的第 `j` 笔（从零起算），越界返回 `none`。 -/
def fm32RawSettledPenAt (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (j : Nat) : Option (Pen P) :=
  fm32MergedSettledPenAt r tie (klineNormalize policy h) j

/-- 合并 K 线历史上的总笔数，观察下标不参与计数。 -/
def fm32MergedPenCount (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (_i : Nat) : Nat :=
  (parsePens r h tie).length

/-- 合并 K 线历史上终点中心合并下标不大于 `i` 的笔数。 -/
def fm32MergedPenCountUpTo (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Nat :=
  ((parsePens r h tie).filter fun q => decide (q.stop.pivot.center ≤ i)).length

/-- 合并 K 线历史上去掉末一笔后，终点中心合并下标不大于 `i` 的笔数。 -/
def fm32MergedSettledPenCountUpTo (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Nat :=
  ((parsePens r h tie).dropLast.filter fun q => decide (q.stop.pivot.center ≤ i)).length

/-- 原始 K 线历史经归并解析后的总笔数，观察下标不参与计数。 -/
def fm32RawPenCount (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (_i : Nat) : Nat :=
  (parsePens r (klineNormalize policy h) tie).length

/-- 原始 K 线历史经归并解析后，终点中心合并项的原始来源末端不大于 `i` 的笔数。 -/
def fm32RawPenCountUpToEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Nat :=
  ((parsePens r (klineNormalize policy h) tie).filter fun q =>
    decide (q.stop.pivot.middle.source.last ≤ i)).length

/-- 原始 K 线历史经归并解析并去掉末一笔后，终点中心合并项的原始来源末端不大于 `i` 的笔数。 -/
def fm32RawSettledPenCountUpToEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Nat :=
  ((parsePens r (klineNormalize policy h) tie).dropLast.filter fun q =>
    decide (q.stop.pivot.middle.source.last ≤ i)).length

/-- 合并 K 线历史上终点中心合并下标恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32MergedPenEndingAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Option (Pen P) :=
  (parsePens r h tie).find? fun q => q.stop.pivot.center == i

/-- 合并 K 线历史上去掉末一笔后，终点中心合并下标恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32MergedSettledPenEndingAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Option (Pen P) :=
  (parsePens r h tie).dropLast.find? fun q => q.stop.pivot.center == i

/-- 合并 K 线历史上去掉末一笔后，起点中心合并下标恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32MergedSettledPenStartingAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Option (Pen P) :=
  (parsePens r h tie).dropLast.find? fun q => q.start.pivot.center == i

/-- 合并 K 线历史上合并下标 `i` 是否为保留笔端点（`penPivots` 的中心）。 -/
def fm32MergedHasPivotAt (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P))
    (i : Nat) : Bool :=
  (penPivots r h tie).any fun f => f.center == i

/-- 原始 K 线历史经归并解析并去掉末一笔后，终点中心合并项的原始来源末端恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32RawSettledPenEndingAtEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Option (Pen P) :=
  (parsePens r (klineNormalize policy h) tie).dropLast.find? fun q =>
    q.stop.pivot.middle.source.last == i

/-- 原始 K 线历史经归并后去掉归并末项再解析，终点右翼合并项的原始来源末端恰为 `i` 的首支笔，无匹配返回 `none`。 -/
def fm32RawSettledPenAtRightEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Option (Pen P) :=
  (parsePens r (klineNormalize policy h).dropLast tie).find? fun q =>
    q.stop.pivot.right.source.last == i

/-- 原始 K 线历史经归并后，是否存在中心合并项的原始来源末端恰为 `i` 的保留笔端点。 -/
def fm32RawHasPivotAtEnd (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (h : History (Bar P)) (i : Nat) : Bool :=
  (penPivots r (klineNormalize policy h) tie).any fun f => f.middle.source.last == i

end

/-! ## 私有辅助引理：第 4、5 项 -/

private theorem source_chain_gap (ms : List (MergedBar P))
    (hch : ms.IsChain (fun a b => a.source.last + 1 = b.source.first)) :
    ∀ {i j : Nat} (hi : i < ms.length) (hj : j < ms.length),
      i < j → ms[i].source.last + (j - i) ≤ ms[j].source.first := by
  intro i j hi hj hlt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction d with
  | zero =>
    have hstep := List.isChain_iff_getElem.mp hch i (by omega)
    simpa using Nat.le_of_eq hstep
  | succ d ih =>
    have hmid : i + d + 1 < ms.length := by omega
    have hprev := ih hmid (by omega)
    have hstep := List.isChain_iff_getElem.mp hch (i + d + 1) (by omega)
    have hord := ms[i + d + 1].source.ordered
    have heq : i + (d + 1) + 1 = i + d + 1 + 1 := by omega
    simp only [heq]
    omega

private theorem source_last_le_of_chain (ms : List (MergedBar P))
    (hch : ms.IsChain (fun a b => a.source.last + 1 = b.source.first)) :
    ∀ {i j : Nat} (hi : i < ms.length) (hj : j < ms.length),
      i ≤ j → ms[i].source.last ≤ ms[j].source.last := by
  intro i j hi hj hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hgap := source_chain_gap ms hch hi hj hlt
    have hord := ms[j].source.ordered
    omega

private theorem klineNormalize_source_last_lt (policy : InitIncludePolicy) (raw : List (Bar P))
    {i : Nat} (hi : i < (klineNormalize policy raw).length) :
    (klineNormalize policy raw)[i].source.last < raw.length := by
  set ms := klineNormalize policy raw
  have hlast_idx : ms.length - 1 < ms.length := by omega
  have hle := source_last_le_of_chain ms (Chan.Proofs.KlineBasics.klineNormalize_source_chain policy raw)
    hi hlast_idx (by omega)
  have hgetLast : ms.getLast? = some ms[ms.length - 1] := by
    rw [List.getLast?_eq_getElem?]
    simp [hlast_idx]
  have hlast_eq := Chan.Proofs.KlineBasics.klineNormalize_getLast_source policy raw _ hgetLast
  change ms[i].source.last < raw.length
  omega

private theorem extremeAt_in_middle_source (policy : InitIncludePolicy) (raw : List (Bar P))
    {f : LocalFractal P} (hf : f ∈ scanLocalFractals (klineNormalize policy raw)) :
    f.middle.source.first ≤ f.extremeAt ∧ f.extremeAt ≤ f.middle.source.last := by
  have hget := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hf).2.1
  have hmem : f.middle ∈ klineNormalize policy raw := List.mem_of_getElem? hget
  cases hk : f.kind with
  | top =>
    have hh := Chan.Proofs.KlineBasics.klineNormalize_highAt policy raw f.middle hmem
    simp [LocalFractal.extremeAt, hk, hh.1, hh.2.1]
  | bottom =>
    have hl := Chan.Proofs.KlineBasics.klineNormalize_lowAt policy raw f.middle hmem
    simp [LocalFractal.extremeAt, hk, hl.1, hl.2.1]

private theorem parsePens_ne_nil_exists_pair (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (hne : parsePens r bars tie ≠ []) :
    ∃ a b, a ∈ scanLocalFractals bars ∧ b ∈ scanLocalFractals bars ∧ ValidPenPair r bars a b := by
  have hlen : 0 < (parsePens r bars tie).length := List.length_pos_iff.mpr hne
  rw [Chan.Proofs.PenBridge.parsePens_length_eq r bars tie] at hlen
  have hsub := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r bars tie).1
  have hch := Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bars tie
  rcases hps : penPivots r bars tie with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hps] at hlen; simp at hlen
  · rw [hps] at hlen; simp at hlen
  · rw [hps] at hsub hch
    exact ⟨a, b, hsub.subset (by simp), hsub.subset (by simp),
      (List.isChain_cons_cons.mp hch).1⟩

private theorem parsePens_klineNormalize_eq_nil_of_raw_len_le (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (raw : List (Bar P))
    (hlen : raw.length ≤ r.minRawSpan + 3) :
    parsePens r (klineNormalize policy raw) tie = [] := by
  by_contra hne
  obtain ⟨a, b, ha, hb, hvp⟩ := parsePens_ne_nil_exists_pair r tie _ hne
  set ms := klineNormalize policy raw
  have ha_get := Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? ms ha
  have hb_get := Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? ms hb
  simp only [LocalFractal.center] at ha_get hb_get
  have ha_ext := extremeAt_in_middle_source policy raw ha
  have hb_ext := extremeAt_in_middle_source policy raw hb
  have hch := Chan.Proofs.KlineBasics.klineNormalize_source_chain policy raw
  have ha_lt : a.first + 1 < ms.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha_get
    cases ha_get.2.1
  have hb_lt : b.first + 2 < ms.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb_get
    cases hb_get.2.2
  have ha_left_eq : ms[a.first]'(by omega) = a.left := by
    have h := ha_get.1
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have ha_mid_eq : ms[a.first + 1]'ha_lt = a.middle := by
    have h := ha_get.2.1
    rw [List.getElem?_eq_getElem ha_lt] at h
    exact Option.some.inj h
  have hb_mid_eq : ms[b.first + 1]'(by omega) = b.middle := by
    have h := hb_get.2.1
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hb_right_eq : ms[b.first + 2]'hb_lt = b.right := by
    have h := hb_get.2.2
    rw [List.getElem?_eq_getElem hb_lt] at h
    exact Option.some.inj h
  have hstep_a := List.isChain_iff_getElem.mp hch a.first (by omega)
  change ms[a.first].source.last + 1 = ms[a.first + 1].source.first at hstep_a
  rw [ha_left_eq, ha_mid_eq] at hstep_a
  have hstep_b := List.isChain_iff_getElem.mp hch (b.first + 1) (by omega)
  change ms[b.first + 1].source.last + 1 = ms[b.first + 2].source.first at hstep_b
  rw [hb_mid_eq, hb_right_eq] at hstep_b
  have hb_right_lt := klineNormalize_source_last_lt policy raw hb_lt
  change ms[b.first + 2].source.last < raw.length at hb_right_lt
  rw [hb_right_eq] at hb_right_lt
  have hord_right := b.right.source.ordered
  have hraw_span := hvp.2.2.2.1
  omega

public section

/-! ## 第 4 项：分型边沿规则的必要性边界 -/

/-- 当笔规则开启 `requireDisjointFractal = true` 且 `ValidPenPair r bars a b` 成立时，
两端的极值价格严格越过对方及自身的分型边沿：底到顶满足 `fractalEdge a < b.extreme` 且 `a.extreme < fractalEdge b`，
顶到底满足 `b.extreme < fractalEdge a` 且 `fractalEdge b < a.extreme`。 -/
theorem fm32_disjoint_validPenPair_crosses_fractalEdge (r : PenRule) (bars : List (MergedBar P))
    (a b : LocalFractal P) (hdisj : r.requireDisjointFractal = true)
    (hvp : ValidPenPair r bars a b) :
    (a.kind = .bottom → fractalEdge a < b.extreme ∧ a.extreme < fractalEdge b) ∧
    (a.kind = .top → b.extreme < fractalEdge a ∧ fractalEdge b < a.extreme) := by
  have hkind : a.kind ≠ b.kind := hvp.1
  have hfr := hvp.2.2.2.2.2.1 hdisj
  have hae := Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint a
  have hbe := Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint b
  constructor
  · intro ha
    have hb : b.kind = .top := by cases hbk : b.kind <;> simp_all
    simp only [ha, ↓reduceIte, Bar.strictUp] at hfr
    simp only [fractalEdge, ha, hb] at hae hbe ⊢
    rw [hae, hbe]
    exact ⟨hfr.2, hfr.1⟩
  · intro ha
    have hb : b.kind = .bottom := by cases hbk : b.kind <;> simp_all
    simp only [ha, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hfr
    simp only [fractalEdge, ha, hb] at hae hbe ⊢
    rw [hae, hbe]
    exact ⟨hfr.1, hfr.2⟩

/-- 不要求 `requireDisjointFractal = true`，只要 `a ∈ scanLocalFractals bars` 且 `ValidPenPair r bars a b`，
终点极值必严格越过起点中心对应侧边界且不弱于起点右翼对应侧边界（左翼不受约束）。 -/
theorem fm32_validPenPair_crosses_right_wing (r : PenRule) (bars : List (MergedBar P))
    (a b : LocalFractal P) (ha : a ∈ scanLocalFractals bars)
    (hvp : ValidPenPair r bars a b) :
    (a.kind = .bottom → a.middle.range.hi < b.extreme ∧ a.right.range.hi ≤ b.extreme) ∧
    (a.kind = .top → b.extreme < a.middle.range.lo ∧ b.extreme ≤ a.right.range.lo) := by
  have hkind : a.kind ≠ b.kind := hvp.1
  have hspan : a.first + 3 ≤ b.first := hvp.2.1
  have hmid := hvp.2.2.2.2.1
  have henv := hvp.2.2.2.2.2.2
  have hright_get : bars[a.first + 2]? = some a.right :=
    (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bars ha).2.2
  have hright_mem : a.right ∈ (bars.drop a.center).take (b.center - a.center + 1) := by
    have hidx : 1 < b.center - a.center + 1 := by simp only [LocalFractal.center]; omega
    have hget : ((bars.drop a.center).take (b.center - a.center + 1))[1]? = some a.right := by
      rw [List.getElem?_take_of_lt hidx, List.getElem?_drop]
      simpa [LocalFractal.center, Nat.add_assoc] using hright_get
    exact List.mem_of_getElem? hget
  have hright_env := List.all_eq_true.mp henv a.right hright_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hright_env
  constructor
  · intro hak
    have hbk : b.kind = .top := by cases h : b.kind <;> simp_all
    simp only [hak, ↓reduceIte, Bar.strictUp] at hmid
    have ha_ext : a.extreme = a.middle.range.lo := by simp [LocalFractal.extreme, hak]
    have hb_ext : b.extreme = b.middle.range.hi := by simp [LocalFractal.extreme, hbk]
    have hlt : a.extreme < b.extreme := by
      rw [ha_ext, hb_ext]
      exact lt_of_le_of_lt a.middle.range.ordered hmid.2
    have hmax : max a.extreme b.extreme = b.extreme := max_eq_right (le_of_lt hlt)
    rw [hmax] at hright_env
    exact ⟨by rw [hb_ext]; exact hmid.2, hright_env.2⟩
  · intro hak
    have hbk : b.kind = .bottom := by cases h : b.kind <;> simp_all
    simp only [hak, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hmid
    have ha_ext : a.extreme = a.middle.range.hi := by simp [LocalFractal.extreme, hak]
    have hb_ext : b.extreme = b.middle.range.lo := by simp [LocalFractal.extreme, hbk]
    have hlt : b.extreme < a.extreme := by
      rw [ha_ext, hb_ext]
      exact lt_of_lt_of_le hmid.1 a.middle.range.ordered
    have hmin : min a.extreme b.extreme = b.extreme := min_eq_right (le_of_lt hlt)
    rw [hmin] at hright_env
    exact ⟨by rw [hb_ext]; exact hmid.1, hright_env.1⟩

/-! ## 第 5 项：三条笔规则的单向包含与最小长度下界 -/

/-- 对任意合并 K 线列与分型对，满足 `sixBarPenRule` 的合法笔对必然满足 `newPenRule`。 -/
theorem fm32_validPenPair_sixBar_imp_new (bars : List (MergedBar P)) (a b : LocalFractal P)
    (h : ValidPenPair sixBarPenRule bars a b) :
    ValidPenPair newPenRule bars a b := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  have hraw := h.2.2.2.1
  simp only [sixBarPenRule, newPenRule] at hraw ⊢
  omega

/-- 在由 `klineNormalize policy raw` 得到的归并 K 线列上，扫描出的任意一对分型若满足 `oldPenRule`，
则必然满足 `newPenRule`。 -/
theorem fm32_validPenPair_old_imp_new_normalized (policy : InitIncludePolicy) (raw : List (Bar P))
    (a b : LocalFractal P)
    (ha : a ∈ scanLocalFractals (klineNormalize policy raw))
    (hb : b ∈ scanLocalFractals (klineNormalize policy raw))
    (h : ValidPenPair oldPenRule (klineNormalize policy raw) a b) :
    ValidPenPair newPenRule (klineNormalize policy raw) a b := by
  set ms := klineNormalize policy raw
  have hmspan : a.center + 4 ≤ b.center := h.2.2.1
  have ha_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? ms ha).2.1
  have hb_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? ms hb).2.1
  have ha_lt : a.center < ms.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at ha_get
    cases ha_get
  have hb_lt : b.center < ms.length := by
    by_contra hlt
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hb_get
    cases hb_get
  have ha_mid : ms[a.center]'ha_lt = a.middle := by
    rw [List.getElem?_eq_getElem ha_lt] at ha_get
    exact Option.some.inj ha_get
  have hb_mid : ms[b.center]'hb_lt = b.middle := by
    rw [List.getElem?_eq_getElem hb_lt] at hb_get
    exact Option.some.inj hb_get
  have hgap := source_chain_gap ms (Chan.Proofs.KlineBasics.klineNormalize_source_chain policy raw)
    ha_lt hb_lt (by omega)
  rw [ha_mid, hb_mid] at hgap
  have ha_ext := extremeAt_in_middle_source policy raw ha
  have hb_ext := extremeAt_in_middle_source policy raw hb
  refine ⟨h.1, h.2.1, ?_, ?_, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  · simp only [newPenRule]; omega
  · simp only [newPenRule]; omega

/-- 对任意笔规则与破平策略，长度不超过 5 的合并 K 线列上 `parsePens` 恒返回空表。 -/
theorem fm32_parsePens_eq_nil_of_merged_len_le_five (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (hlen : bars.length ≤ 5) :
    parsePens r bars tie = [] := by
  by_contra hne
  obtain ⟨a, b, _, hb, hvp⟩ := parsePens_ne_nil_exists_pair r tie bars hne
  have hspan : a.first + 3 ≤ b.first := hvp.2.1
  have hb_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bars hb).2.2
  have hb_lt : b.first + 2 < bars.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb_get
    cases hb_get
  omega

/-- 对任意初始包含策略与破平策略，长度不超过 6 的原始 K 线列经归并后在 `oldPenRule` 与 `newPenRule`
下均输出空笔表，从而二者输出相等。 -/
theorem fm32_old_new_eq_of_raw_len_le_six (policy : InitIncludePolicy) (tie : PenTiePolicy)
    (raw : List (Bar P)) (hlen : raw.length ≤ 6) :
    parsePens oldPenRule (klineNormalize policy raw) tie = [] ∧
    parsePens newPenRule (klineNormalize policy raw) tie = [] := by
  constructor
  · by_contra hne
    obtain ⟨a, b, _, hb, hvp⟩ := parsePens_ne_nil_exists_pair oldPenRule tie _ hne
    have hmspan : a.center + 4 ≤ b.center := hvp.2.2.1
    have hb_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hb).2.2
    have hb_lt : b.first + 2 < (klineNormalize policy raw).length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb_get
      cases hb_get
    have hle := Chan.Proofs.KlineBasics.klineNormalize_length_le policy raw
    simp only [LocalFractal.center] at hmspan
    omega
  · exact parsePens_klineNormalize_eq_nil_of_raw_len_le policy newPenRule tie raw (by simpa [newPenRule] using hlen)

/-- 对任意初始包含策略与破平策略，长度不超过 7 的原始 K 线列经归并后在 `sixBarPenRule`
下恒输出空笔表。 -/
theorem fm32_sixBar_eq_nil_of_raw_len_le_seven (policy : InitIncludePolicy) (tie : PenTiePolicy)
    (raw : List (Bar P)) (hlen : raw.length ≤ 7) :
    parsePens sixBarPenRule (klineNormalize policy raw) tie = [] :=
  parsePens_klineNormalize_eq_nil_of_raw_len_le policy sixBarPenRule tie raw (by simpa [sixBarPenRule] using hlen)

end

/-! ## 私有辅助引理：点价构造、扫描定位与第 6 项 -/

private def mkPt (p : P) : Bar P := ⟨p, p, le_rfl⟩

private def mkPtMerged (p : P) (i : Nat) : MergedBar P := MergedBar.singleton (mkPt p) i

private def mkPts (xs : List P) : List (MergedBar P) :=
  xs.zipIdx.map fun (v, i) => mkPtMerged v i

private theorem bar_eq_iff {a b : Bar P} : a = b ↔ a.lo = b.lo ∧ a.hi = b.hi := by
  cases a; cases b; simp

private theorem mkPt_strictUp_iff {a b : P} : (mkPt a).strictUp (mkPt b) ↔ a < b := by
  simp [mkPt, Bar.strictUp]

private theorem mkPt_strictDown_iff {a b : P} : (mkPt a).strictDown (mkPt b) ↔ b < a := by
  simp [mkPt, Bar.strictDown, Bar.strictUp]

private theorem mkPt_not_hasInclusion_of_ne {a b : P} (hne : a ≠ b) :
    ¬ hasInclusion (mkPt a) (mkPt b) := by
  rw [Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict]
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl (mkPt_strictUp_iff.mpr h)
  · exact Or.inr (mkPt_strictDown_iff.mpr h)

private theorem mkPts_length (xs : List P) : (mkPts xs).length = xs.length := by
  simp [mkPts]

private theorem mkPts_getElem (xs : List P) {i : Nat} (hi : i < xs.length) :
    (mkPts xs)[i]'(by simpa [mkPts_length] using hi) = mkPtMerged xs[i] i := by
  simp [mkPts]

private theorem mkPts_isInclusionFree_of_adj_ne (xs : List P)
    (hadj : ∀ i (hi : i + 1 < xs.length), xs[i] ≠ xs[i + 1]) :
    IsInclusionFree (mkPts xs) := by
  rw [IsInclusionFree, List.isChain_iff_getElem]
  intro i hi
  have hi' : i + 1 < xs.length := by simpa [mkPts_length] using hi
  rw [mkPts_getElem xs (by omega), mkPts_getElem xs hi']
  exact mkPt_not_hasInclusion_of_ne (hadj i hi')

private theorem localFractal_eq_of_first_eq (bs : List (MergedBar P))
    {f g : LocalFractal P} (hf : f ∈ scanLocalFractals bs) (hg : g ∈ scanLocalFractals bs)
    (hfirst : f.first = g.first) : f = g := by
  have hfg := Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bs hf
  have hgg := Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bs hg
  have hl : f.left = g.left := Option.some.inj (hfg.1.symm.trans (by rw [hfirst]; exact hgg.1))
  have hm : f.middle = g.middle := Option.some.inj (hfg.2.1.symm.trans (by simp only [LocalFractal.center, hfirst]; exact hgg.2.1))
  have hr : f.right = g.right := Option.some.inj (hfg.2.2.symm.trans (by rw [hfirst]; exact hgg.2.2))
  have hk : f.kind = g.kind := by
    have hsf := f.shape
    have hsg := g.shape
    rw [hl, hm, hr] at hsf
    have heq := hsf.symm.trans hsg
    cases hfk : f.kind <;> cases hgk : g.kind <;> simp_all
  cases f; cases g
  simp only at hfirst hl hm hr hk
  subst hfirst; subst hl; subst hm; subst hr; subst hk
  rfl

private theorem scanFractalsFrom_mem_of_getElem? (i : Nat) (bs : List (MergedBar P))
    {k : Nat} {a b c : MergedBar P}
    (ha : bs[k]? = some a) (hb : bs[k + 1]? = some b) (hc : bs[k + 2]? = some c)
    (kind : FractalKind)
    (hshape : classifyTriple a.range b.range c.range =
      some (match kind with | .top => .top | .bottom => .bottom)) :
    (⟨i + k, a, b, c, kind, hshape⟩ : LocalFractal P) ∈ scanFractalsFrom i bs := by
  induction bs generalizing i k with
  | nil => simp at ha
  | cons x rest ih =>
    cases rest with
    | nil => simp at hb
    | cons y rest' =>
      cases rest' with
      | nil => simp at hc
      | cons z rest'' =>
        cases k with
        | zero =>
          simp only [Nat.zero_add, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.some.injEq] at ha hb hc
          subst ha; subst hb; subst hc
          cases kind with
          | top =>
            dsimp only at hshape
            simp only [scanFractalsFrom, Nat.add_zero]
            split
            · exact List.mem_cons_self
            · rename_i heq; rw [hshape] at heq; cases heq
            · rename_i hne1 _; exact absurd hshape hne1
          | bottom =>
            dsimp only at hshape
            simp only [scanFractalsFrom, Nat.add_zero]
            split
            · rename_i heq; rw [hshape] at heq; cases heq
            · exact List.mem_cons_self
            · rename_i _ hne2; exact absurd hshape hne2
        | succ k' =>
          have hmem := ih (i + 1) (k := k') ha hb hc
          have heq : i + (k' + 1) = (i + 1) + k' := by omega
          rw [heq]
          simp only [scanFractalsFrom]
          split
          · exact List.mem_cons_of_mem _ hmem
          · exact List.mem_cons_of_mem _ hmem
          · exact hmem

private theorem mem_scanLocalFractals_of_getElem? (bs : List (MergedBar P))
    {k : Nat} {a b c : MergedBar P}
    (ha : bs[k]? = some a) (hb : bs[k + 1]? = some b) (hc : bs[k + 2]? = some c)
    (kind : FractalKind)
    (hshape : classifyTriple a.range b.range c.range =
      some (match kind with | .top => .top | .bottom => .bottom)) :
    (⟨k, a, b, c, kind, hshape⟩ : LocalFractal P) ∈ scanLocalFractals bs := by
  simpa [scanLocalFractals] using scanFractalsFrom_mem_of_getElem? 0 bs ha hb hc kind hshape

private theorem classifyTriple_mkPt_bottom {a b c : P} (hab : b < a) (hbc : b < c) :
    classifyTriple (mkPt a) (mkPt b) (mkPt c) = some .bottom := by
  rw [Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape]
  exact ⟨mkPt_strictDown_iff.mpr hab, mkPt_strictUp_iff.mpr hbc⟩

private theorem classifyTriple_mkPt_top {a b c : P} (hab : a < b) (hbc : c < b) :
    classifyTriple (mkPt a) (mkPt b) (mkPt c) = some .top := by
  rw [Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape]
  exact ⟨mkPt_strictUp_iff.mpr hab, mkPt_strictDown_iff.mpr hbc⟩

private def oscVal (p₀ p₁ p₂ p₃ : P) (m i : Nat) : P :=
  if i = 0 then p₁
  else if i = 1 then p₀
  else if i = 2 then p₁
  else if i < 2 * m + 3 then
    if i % 2 = 1 then p₂ else p₁
  else if i = 2 * m + 3 then p₂
  else if i = 2 * m + 4 then p₃
  else p₂

private def oscList (p₀ p₁ p₂ p₃ : P) (m : Nat) : List P :=
  List.ofFn fun i : Fin (2 * m + 6) => oscVal p₀ p₁ p₂ p₃ m i.val

omit [LinearOrder P] in
private theorem oscList_getElem (p₀ p₁ p₂ p₃ : P) (m : Nat) {i : Nat} (hi : i < 2 * m + 6) :
    (oscList p₀ p₁ p₂ p₃ m)[i]'(by rw [oscList, List.length_ofFn]; exact hi) =
      oscVal p₀ p₁ p₂ p₃ m i := by
  unfold oscList
  exact List.getElem_ofFn _

omit [LinearOrder P] in
private theorem oscVal_eq_p2_of_odd {p₀ p₁ p₂ p₃ : P} {m i : Nat}
    (h1 : 3 ≤ i) (h2 : i < 2 * m + 3) (hodd : i % 2 = 1) :
    oscVal p₀ p₁ p₂ p₃ m i = p₂ := by
  unfold oscVal
  have hn0 : i ≠ 0 := by omega
  have hn1 : i ≠ 1 := by omega
  have hn2 : i ≠ 2 := by omega
  simp [hn0, hn1, hn2, h2, hodd]

omit [LinearOrder P] in
private theorem oscVal_eq_p1_of_even {p₀ p₁ p₂ p₃ : P} {m i : Nat}
    (h1 : 3 ≤ i) (h2 : i < 2 * m + 3) (heven : i % 2 = 0) :
    oscVal p₀ p₁ p₂ p₃ m i = p₁ := by
  unfold oscVal
  have hn0 : i ≠ 0 := by omega
  have hn1 : i ≠ 1 := by omega
  have hn2 : i ≠ 2 := by omega
  have hno : ¬ (i % 2 = 1) := by omega
  simp [hn0, hn1, hn2, h2, hno]

omit [LinearOrder P] in
private theorem oscVal_end3 (p₀ p₁ p₂ p₃ : P) (m : Nat) :
    oscVal p₀ p₁ p₂ p₃ m (2 * m + 3) = p₂ := by
  unfold oscVal
  have h2 : 2 * m + 3 ≠ 1 := by omega
  have h3 : 2 * m + 3 ≠ 2 := by omega
  simp [h2, h3]

omit [LinearOrder P] in
private theorem oscVal_end4 (p₀ p₁ p₂ p₃ : P) (m : Nat) :
    oscVal p₀ p₁ p₂ p₃ m (2 * m + 4) = p₃ := by
  unfold oscVal
  have h2 : 2 * m + 4 ≠ 1 := by omega
  have h3 : 2 * m + 4 ≠ 2 := by omega
  have h4 : ¬ (2 * m + 4 < 2 * m + 3) := by omega
  simp [h2, h3, h4]

omit [LinearOrder P] in
private theorem oscVal_end5 (p₀ p₁ p₂ p₃ : P) (m : Nat) :
    oscVal p₀ p₁ p₂ p₃ m (2 * m + 5) = p₂ := by
  unfold oscVal
  have h2 : 2 * m + 5 ≠ 1 := by omega
  have h3 : 2 * m + 5 ≠ 2 := by omega
  have h4 : ¬ (2 * m + 5 < 2 * m + 3) := by omega
  simp [h2, h3, h4]

private theorem oscVal_adj_ne {p₀ p₁ p₂ p₃ : P} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (m i : Nat) (hi : i + 1 < 2 * m + 6) :
    oscVal p₀ p₁ p₂ p₃ m i ≠ oscVal p₀ p₁ p₂ p₃ m (i + 1) := by
  by_cases h0 : i = 0
  · subst h0; simp [oscVal, ne_of_gt h01]
  by_cases h1 : i = 1
  · subst h1; simp [oscVal, ne_of_lt h01]
  by_cases h2 : i = 2
  · subst h2
    have hv2 : oscVal p₀ p₁ p₂ p₃ m 2 = p₁ := by simp [oscVal]
    have hv3 : oscVal p₀ p₁ p₂ p₃ m 3 = p₂ := by
      by_cases hm : m = 0
      · subst hm; exact oscVal_end3 p₀ p₁ p₂ p₃ 0
      · exact oscVal_eq_p2_of_odd (by omega) (by omega) (by omega)
    rw [hv2, hv3]; exact ne_of_lt h12
  by_cases h3 : i + 1 < 2 * m + 3
  · rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [oscVal_eq_p1_of_even (by omega) (by omega) hev,
          oscVal_eq_p2_of_odd (by omega) h3 (by omega)]
      exact ne_of_lt h12
    · rw [oscVal_eq_p2_of_odd (by omega) (by omega) hodd,
          oscVal_eq_p1_of_even (by omega) h3 (by omega)]
      exact ne_of_gt h12
  by_cases h4 : i + 1 = 2 * m + 3
  · rw [oscVal_eq_p1_of_even (by omega) (by omega) (by omega), h4, oscVal_end3]
    exact ne_of_lt h12
  by_cases h5 : i = 2 * m + 3
  · subst h5; rw [oscVal_end3, show 2 * m + 3 + 1 = 2 * m + 4 by omega, oscVal_end4]
    exact ne_of_lt h23
  · have h6 : i = 2 * m + 4 := by omega
    subst h6; rw [oscVal_end4, show 2 * m + 4 + 1 = 2 * m + 5 by omega, oscVal_end5]
    exact ne_of_gt h23

private theorem oscVal_bounds {p₀ p₁ p₂ p₃ : P} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (m i : Nat) :
    p₀ ≤ oscVal p₀ p₁ p₂ p₃ m i ∧ oscVal p₀ p₁ p₂ p₃ m i ≤ p₃ ∧
    (i ≥ 2 → p₁ ≤ oscVal p₀ p₁ p₂ p₃ m i) ∧
    (i < 2 * m + 4 → oscVal p₀ p₁ p₂ p₃ m i ≤ p₂) := by
  have h02 : p₀ ≤ p₂ := le_of_lt (lt_trans h01 h12)
  have h03 : p₀ ≤ p₃ := le_of_lt (lt_trans h01 (lt_trans h12 h23))
  have h13 : p₁ ≤ p₃ := le_of_lt (lt_trans h12 h23)
  unfold oscVal
  split_ifs
  · exact ⟨le_of_lt h01, h13, fun _ => le_rfl, fun _ => le_of_lt h12⟩
  · exact ⟨le_rfl, h03, fun h => absurd h (by omega), fun _ => h02⟩
  · exact ⟨le_of_lt h01, h13, fun _ => le_rfl, fun _ => le_of_lt h12⟩
  · exact ⟨h02, le_of_lt h23, fun _ => le_of_lt h12, fun _ => le_rfl⟩
  · exact ⟨le_of_lt h01, h13, fun _ => le_rfl, fun _ => le_of_lt h12⟩
  · exact ⟨h02, le_of_lt h23, fun _ => le_of_lt h12, fun _ => le_rfl⟩
  · exact ⟨h03, le_rfl, fun _ => h13, fun h => absurd h (by omega)⟩
  · exact ⟨h02, le_of_lt h23, fun _ => le_of_lt h12, fun _ => le_rfl⟩

private theorem osc_fractal_props {p₀ p₁ p₂ p₃ : P} (h01 : p₀ < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (m : Nat) {f : LocalFractal P} (hf : f ∈ scanLocalFractals (mkPts (oscList p₀ p₁ p₂ p₃ m))) :
    f.first + 2 < 2 * m + 6 ∧
    f.extremeAt = f.center ∧
    f.extreme = oscVal p₀ p₁ p₂ p₃ m f.center ∧
    (f.kind = .bottom →
      (f.first = 0 ∧ f.extreme = p₀) ∨
      (3 ≤ f.first ∧ f.first ≤ 2 * m + 1 ∧ f.extreme = p₁ ∧ f.range = ⟨p₁, p₂, le_of_lt h12⟩)) ∧
    (f.kind = .top →
      (f.first = 2 * m + 3 ∧ f.extreme = p₃) ∨
      (2 ≤ f.first ∧ f.first ≤ 2 * m ∧ f.extreme = p₂)) := by
  set xs := oscList p₀ p₁ p₂ p₃ m
  set bs := mkPts xs
  have hxs_len : xs.length = 2 * m + 6 := List.length_ofFn
  have hget := Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bs hf
  have hlen : bs.length = 2 * m + 6 := by simp [bs, mkPts_length, hxs_len]
  have hlt2 : f.first + 2 < 2 * m + 6 := by
    by_contra h
    have hnone := List.getElem?_eq_none (l := bs) (i := f.first + 2) (by omega)
    rw [hnone] at hget
    cases hget.2.2
  have hl_eq : f.left = mkPtMerged (oscVal p₀ p₁ p₂ p₃ m f.first) f.first := by
    have h := hget.1
    rw [List.getElem?_eq_getElem (by omega), mkPts_getElem xs (by omega),
      oscList_getElem p₀ p₁ p₂ p₃ m (by omega)] at h
    exact (Option.some.inj h).symm
  have hm_eq : f.middle = mkPtMerged (oscVal p₀ p₁ p₂ p₃ m (f.first + 1)) (f.first + 1) := by
    have h := hget.2.1
    simp only [LocalFractal.center] at h
    rw [List.getElem?_eq_getElem (by omega), mkPts_getElem xs (by omega),
      oscList_getElem p₀ p₁ p₂ p₃ m (by omega)] at h
    exact (Option.some.inj h).symm
  have hr_eq : f.right = mkPtMerged (oscVal p₀ p₁ p₂ p₃ m (f.first + 2)) (f.first + 2) := by
    have h := hget.2.2
    rw [List.getElem?_eq_getElem (by omega), mkPts_getElem xs (by omega),
      oscList_getElem p₀ p₁ p₂ p₃ m (by omega)] at h
    exact (Option.some.inj h).symm
  have hextAt : f.extremeAt = f.center := by
    cases hk : f.kind <;> simp [LocalFractal.extremeAt, LocalFractal.center, hk, hm_eq, mkPtMerged, MergedBar.singleton]
  have hext : f.extreme = oscVal p₀ p₁ p₂ p₃ m f.center := by
    cases hk : f.kind <;> simp [LocalFractal.extreme, LocalFractal.center, hk, hm_eq, mkPtMerged, MergedBar.singleton, mkPt]
  have hv3 : oscVal p₀ p₁ p₂ p₃ m 3 = p₂ := by
    by_cases hm : m = 0
    · subst hm; exact oscVal_end3 p₀ p₁ p₂ p₃ 0
    · exact oscVal_eq_p2_of_odd (by omega) (by omega) (by omega)
  refine ⟨hlt2, hextAt, hext, ?_, ?_⟩
  · intro hk
    have hshape := f.shape
    rw [hk] at hshape
    obtain ⟨hd, hu⟩ := (Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape _ _ _ .bottom).mp hshape
    rw [hl_eq, hm_eq] at hd
    rw [hm_eq, hr_eq] at hu
    simp only [mkPtMerged, MergedBar.singleton, mkPt_strictDown_iff] at hd
    simp only [mkPtMerged, MergedBar.singleton, mkPt_strictUp_iff] at hu
    by_cases hf0 : f.first = 0
    · left
      exact ⟨hf0, by rw [hext]; simp [LocalFractal.center, hf0, oscVal]⟩
    by_cases hf1 : f.first = 1
    · exfalso; simp only [hf1, oscVal] at hd; exact absurd hd (not_lt.mpr (le_of_lt h01))
    by_cases hf2 : f.first = 2
    · exfalso
      simp only [hf2] at hd
      have h2v : oscVal p₀ p₁ p₂ p₃ m 2 = p₁ := by simp [oscVal]
      rw [h2v, hv3] at hd
      exact absurd hd (not_lt.mpr (le_of_lt h12))
    by_cases hflast : f.first = 2 * m + 3
    · exfalso
      rw [hflast, oscVal_end3, show 2 * m + 3 + 1 = 2 * m + 4 by omega, oscVal_end4] at hd
      exact absurd hd (not_lt.mpr (le_of_lt h23))
    by_cases hfpen : f.first = 2 * m + 2
    · exfalso
      rw [hfpen, show 2 * m + 2 + 1 = 2 * m + 3 by omega, oscVal_end3,
          oscVal_eq_p1_of_even (by omega) (by omega) (by omega)] at hd
      exact absurd hd (not_lt.mpr (le_of_lt h12))
    · right
      have hrange_f : 3 ≤ f.first ∧ f.first ≤ 2 * m + 1 := by omega
      have hodd : f.first % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one f.first with hev | hodd
        · exfalso
          rw [oscVal_eq_p1_of_even hrange_f.1 (by omega) hev,
              oscVal_eq_p2_of_odd (by omega) (by omega) (by omega)] at hd
          exact absurd hd (not_lt.mpr (le_of_lt h12))
        · exact hodd
      have hvl : oscVal p₀ p₁ p₂ p₃ m f.first = p₂ :=
        oscVal_eq_p2_of_odd hrange_f.1 (by omega) hodd
      have hvm : oscVal p₀ p₁ p₂ p₃ m (f.first + 1) = p₁ :=
        oscVal_eq_p1_of_even (by omega) (by omega) (by omega)
      have hvr : oscVal p₀ p₁ p₂ p₃ m (f.first + 2) = p₂ := by
        by_cases htop : f.first + 2 = 2 * m + 3
        · rw [htop]; exact oscVal_end3 p₀ p₁ p₂ p₃ m
        · exact oscVal_eq_p2_of_odd (by omega) (by omega) (by omega)
      refine ⟨hrange_f.1, hrange_f.2, by rw [hext]; simp [LocalFractal.center, hvm], ?_⟩
      simp only [LocalFractal.range, hullInterval, hl_eq, hm_eq, hr_eq,
        hvl, hvm, hvr, mkPtMerged, MergedBar.singleton, mkPt, List.foldl_cons, List.foldl_nil]
      rw [bar_eq_iff]
      exact ⟨by simp [min_eq_left (le_of_lt h12)], by simp [max_eq_right (le_of_lt h12)]⟩
  · intro hk
    have hshape := f.shape
    rw [hk] at hshape
    obtain ⟨hu, hd⟩ := (Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape _ _ _ .top).mp hshape
    rw [hl_eq, hm_eq] at hu
    rw [hm_eq, hr_eq] at hd
    simp only [mkPtMerged, MergedBar.singleton, mkPt_strictUp_iff] at hu
    simp only [mkPtMerged, MergedBar.singleton, mkPt_strictDown_iff] at hd
    by_cases hflast : f.first = 2 * m + 3
    · left
      refine ⟨hflast, ?_⟩
      rw [hext, LocalFractal.center, hflast, show 2 * m + 3 + 1 = 2 * m + 4 by omega, oscVal_end4]
    by_cases hf0 : f.first = 0
    · exfalso; simp only [hf0, oscVal] at hu; exact absurd hu (not_lt.mpr (le_of_lt h01))
    by_cases hf1 : f.first = 1
    · exfalso
      simp only [hf1] at hd
      have hv2 : oscVal p₀ p₁ p₂ p₃ m 2 = p₁ := by simp [oscVal]
      rw [hv2, hv3] at hd
      exact absurd hd (not_lt.mpr (le_of_lt h12))
    by_cases hfpen : f.first = 2 * m + 2
    · exfalso
      rw [hfpen, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
          show 2 * m + 2 + 2 = 2 * m + 4 by omega, oscVal_end3, oscVal_end4] at hd
      exact absurd hd (not_lt.mpr (le_of_lt h23))
    by_cases hfb : f.first = 2 * m + 1
    · exfalso
      rw [hfb, oscVal_eq_p2_of_odd (by omega) (by omega) (by omega),
          oscVal_eq_p1_of_even (by omega) (by omega) (by omega)] at hu
      exact absurd hu (not_lt.mpr (le_of_lt h12))
    · right
      have hrange_f : 2 ≤ f.first ∧ f.first ≤ 2 * m := by omega
      have heven : f.first % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one f.first with hev | hodd
        · exact hev
        · exfalso
          rw [oscVal_eq_p2_of_odd (by omega) (by omega) hodd,
              oscVal_eq_p1_of_even (by omega) (by omega) (by omega)] at hu
          exact absurd hu (not_lt.mpr (le_of_lt h12))
      have hvm : oscVal p₀ p₁ p₂ p₃ m (f.first + 1) = p₂ :=
        oscVal_eq_p2_of_odd (by omega) (by omega) (by omega)
      exact ⟨hrange_f.1, hrange_f.2, by rw [hext]; simp [LocalFractal.center, hvm]⟩

public section

/-! ## 第 6 项：单根 K 线不可判定笔端点 -/

/-- 若价格类型至少有两个不同值，则对任意笔规则与破平策略，不存在只读当前单根合并 K 线的函数
`g : MergedBar P → Bool`，能在全部无包含合并列上准确判定下标 `i` 是否为 `penPivots` 的中心。 -/
theorem fm32_no_single_merged_bar_pivot_decider [Nontrivial P] (r : PenRule) (tie : PenTiePolicy) :
    ¬ ∃ g : MergedBar P → Bool,
      ∀ (h : History (MergedBar P)) (i : Nat) (hi : i < h.length),
        IsInclusionFree h → g h[i] = fm32MergedHasPivotAt r tie h i := by
  rintro ⟨g, hg⟩
  obtain ⟨x, y, hne⟩ := exists_pair_ne P
  have hlt : min x y < max x y := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using h
    · simpa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] using h
  set a := min x y
  set b := max x y
  set h1 := mkPts [b, a]
  set h2 := mkPts [b, a, b]
  have hfree1 : IsInclusionFree h1 := mkPts_isInclusionFree_of_adj_ne [b, a] fun i hi => by
    have : i = 0 := by simp at hi; omega
    subst this; exact ne_of_gt hlt
  have hfree2 : IsInclusionFree h2 := mkPts_isInclusionFree_of_adj_ne [b, a, b] fun i hi => by
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · exact ne_of_gt hlt
    · exact ne_of_lt hlt
  have hscan1 : scanLocalFractals h1 = [] := rfl
  have hpiv1 : penPivots r h1 tie = [] := by
    have hsub := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r h1 tie).1
    rw [hscan1] at hsub
    exact List.sublist_nil.mp hsub
  have hshape : classifyTriple (mkPt b) (mkPt a) (mkPt b) = some .bottom :=
    classifyTriple_mkPt_bottom hlt hlt
  have hscan2 : scanLocalFractals h2 = [⟨0, mkPtMerged b 0, mkPtMerged a 1, mkPtMerged b 2, .bottom, hshape⟩] := by
    change scanFractalsFrom 0 [mkPtMerged b 0, mkPtMerged a 1, mkPtMerged b 2] = _
    simp only [scanFractalsFrom]
    split
    · rename_i heq; change classifyTriple (mkPt b) (mkPt a) (mkPt b) = _ at heq; rw [hshape] at heq; cases heq
    · rfl
    · rename_i heq; exfalso; exact heq (by simpa [mkPtMerged, MergedBar.singleton] using hshape)
  have hpiv2 : penPivots r h2 tie = scanLocalFractals h2 := by
    have hch : (scanLocalFractals h2).IsChain (ValidPenPair r h2) := by
      rw [hscan2]; exact List.isChain_singleton _
    exact (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r h2 hfree2 hch).2.2.2 tie
  have hg1 := hg h1 1 (by simp [h1, mkPts]) hfree1
  have hg2 := hg h2 1 (by simp [h2, mkPts]) hfree2
  have heq_bar : h1[1]'(by simp [h1, mkPts]) = h2[1]'(by simp [h2, mkPts]) := rfl
  rw [heq_bar] at hg1
  have h1_false : fm32MergedHasPivotAt r tie h1 1 = false := by
    simp [fm32MergedHasPivotAt, hpiv1]
  have h2_true : fm32MergedHasPivotAt r tie h2 1 = true := by
    simp [fm32MergedHasPivotAt, hpiv2, hscan2, LocalFractal.center]
  rw [h1_false] at hg1
  rw [h2_true] at hg2
  exact Bool.false_ne_true (hg1.symm.trans hg2)

/-- 若价格类型至少有两个不同值，则对任意初始包含策略、笔规则与破平策略，不存在只读当前单根原始 K 线的函数
`g : Bar P → Bool`，能在全部原始 K 线历史上准确判定下标 `i` 是否为归并后 `penPivots` 中心的原始来源末端。 -/
theorem fm32_no_single_raw_bar_pivot_decider [Nontrivial P] (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) :
    ¬ ∃ g : Bar P → Bool,
      ∀ (h : History (Bar P)) (i : Nat) (hi : i < h.length),
        g h[i] = fm32RawHasPivotAtEnd policy r tie h i := by
  rintro ⟨g, hg⟩
  obtain ⟨x, y, hne⟩ := exists_pair_ne P
  have hlt : min x y < max x y := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using h
    · simpa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] using h
  set a := min x y
  set b := max x y
  set r1 : History (Bar P) := [mkPt b, mkPt a]
  set r2 : History (Bar P) := [mkPt b, mkPt a, mkPt b]
  have hch1 : r1.IsChain (fun u v => ¬ hasInclusion u v) :=
    List.isChain_cons_cons.mpr ⟨mkPt_not_hasInclusion_of_ne (ne_of_gt hlt), List.isChain_singleton _⟩
  have hch2 : r2.IsChain (fun u v => ¬ hasInclusion u v) :=
    List.isChain_cons_cons.mpr ⟨mkPt_not_hasInclusion_of_ne (ne_of_gt hlt),
      List.isChain_cons_cons.mpr ⟨mkPt_not_hasInclusion_of_ne (ne_of_lt hlt), List.isChain_singleton _⟩⟩
  have hnorm1 : klineNormalize policy r1 = mkPts [b, a] := by
    rw [Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree policy r1 hch1]
    rfl
  have hnorm2 : klineNormalize policy r2 = mkPts [b, a, b] := by
    rw [Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree policy r2 hch2]
    rfl
  have hfree2 : IsInclusionFree (mkPts [b, a, b]) := mkPts_isInclusionFree_of_adj_ne [b, a, b] fun i hi => by
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · exact ne_of_gt hlt
    · exact ne_of_lt hlt
  have hscan1 : scanLocalFractals (mkPts [b, a]) = [] := rfl
  have hpiv1 : penPivots r (mkPts [b, a]) tie = [] := by
    have hsub := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r (mkPts [b, a]) tie).1
    rw [hscan1] at hsub
    exact List.sublist_nil.mp hsub
  have hshape : classifyTriple (mkPt b) (mkPt a) (mkPt b) = some .bottom :=
    classifyTriple_mkPt_bottom hlt hlt
  have hscan2 : scanLocalFractals (mkPts [b, a, b]) =
      [⟨0, mkPtMerged b 0, mkPtMerged a 1, mkPtMerged b 2, .bottom, hshape⟩] := by
    change scanFractalsFrom 0 [mkPtMerged b 0, mkPtMerged a 1, mkPtMerged b 2] = _
    simp only [scanFractalsFrom]
    split
    · rename_i heq; change classifyTriple (mkPt b) (mkPt a) (mkPt b) = _ at heq; rw [hshape] at heq; cases heq
    · rfl
    · rename_i heq; exfalso; exact heq (by simpa [mkPtMerged, MergedBar.singleton] using hshape)
  have hpiv2 : penPivots r (mkPts [b, a, b]) tie = scanLocalFractals (mkPts [b, a, b]) := by
    have hch : (scanLocalFractals (mkPts [b, a, b])).IsChain (ValidPenPair r (mkPts [b, a, b])) := by
      rw [hscan2]; exact List.isChain_singleton _
    exact (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _ hfree2 hch).2.2.2 tie
  have hg1 := hg r1 1 (by simp [r1])
  have hg2 := hg r2 1 (by simp [r2])
  have heq_bar : r1[1]'(by simp [r1]) = r2[1]'(by simp [r2]) := rfl
  rw [heq_bar] at hg1
  have h1_false : fm32RawHasPivotAtEnd policy r tie r1 1 = false := by
    simp [fm32RawHasPivotAtEnd, hnorm1, hpiv1]
  have h2_true : fm32RawHasPivotAtEnd policy r tie r2 1 = true := by
    simp [fm32RawHasPivotAtEnd, hnorm2, hpiv2, hscan2, mkPtMerged, MergedBar.singleton]
  rw [h1_false] at hg1
  rw [h2_true] at hg2
  exact Bool.false_ne_true (hg1.symm.trans hg2)

/-- 若价格类型存在四个严格递增的值，则对任意笔规则与破平策略，不存在只读当前单根合并 K 线的函数
`g : MergedBar P → Bool`，能在全部无包含合并列上准确判定下标 `i` 是否为 `parsePens` 某支笔的终点中心。 -/
theorem fm32_no_single_merged_bar_pen_endpoint_decider (h4 : fm32HasFourOrdered P)
    (r : PenRule) (tie : PenTiePolicy) :
    ¬ ∃ g : MergedBar P → Bool,
      ∀ (h : History (MergedBar P)) (i : Nat) (hi : i < h.length),
        IsInclusionFree h → g h[i] = (fm32MergedPenEndingAt r tie h i).isSome := by
  rintro ⟨g, hg⟩
  obtain ⟨p₀, p₁, p₂, p₃, h01, h12, h23⟩ := h4
  set S := max 3 (max r.minMergedSpan (r.minRawSpan + 1))
  set m := (S - 2) / 2
  have hS3 : 3 ≤ S := le_max_left _ _
  have hm_hi : 2 * m + 3 ≥ S := by omega
  have hm_lo : 2 * m - 1 < S := by omega
  set xs := oscList p₀ p₁ p₂ p₃ m
  have hxs_len : xs.length = 2 * m + 6 := List.length_ofFn
  set h2 := mkPts xs
  set h1 := h2.take (2 * m + 5)
  have h2_len : h2.length = 2 * m + 6 := by simp [h2, mkPts_length, hxs_len]
  have h1_len : h1.length = 2 * m + 5 := by simp [h1, h2_len]
  have hfree2 : IsInclusionFree h2 :=
    mkPts_isInclusionFree_of_adj_ne xs fun i hi => by
      have hi' : i + 1 < 2 * m + 6 := by omega
      rw [oscList_getElem p₀ p₁ p₂ p₃ m (by omega), oscList_getElem p₀ p₁ p₂ p₃ m hi']
      exact oscVal_adj_ne h01 h12 h23 m i hi'
  have hfree1 : IsInclusionFree h1 := by
    rw [IsInclusionFree, List.isChain_iff_getElem]
    intro i hi
    have hch2 := List.isChain_iff_getElem.mp hfree2 i (by omega)
    simpa [h1] using hch2
  have hshape_a : classifyTriple (mkPt p₁) (mkPt p₀) (mkPt p₁) = some .bottom :=
    classifyTriple_mkPt_bottom h01 h01
  have hshape_b : classifyTriple (mkPt p₂) (mkPt p₃) (mkPt p₂) = some .top :=
    classifyTriple_mkPt_top h23 h23
  let a : LocalFractal P := ⟨0, mkPtMerged p₁ 0, mkPtMerged p₀ 1, mkPtMerged p₁ 2, .bottom, hshape_a⟩
  let b : LocalFractal P := ⟨2 * m + 3, mkPtMerged p₂ (2 * m + 3), mkPtMerged p₃ (2 * m + 4),
    mkPtMerged p₂ (2 * m + 5), .top, hshape_b⟩
  have hget_h2 : ∀ i (hi : i < 2 * m + 6), h2[i]? = some (mkPtMerged (oscVal p₀ p₁ p₂ p₃ m i) i) := by
    intro i hi
    rw [List.getElem?_eq_getElem (by omega), mkPts_getElem xs (by omega), oscList_getElem p₀ p₁ p₂ p₃ m hi]
  have ha_mem : a ∈ scanLocalFractals h2 := by
    apply mem_scanLocalFractals_of_getElem? h2 (k := 0)
    · simpa [oscVal] using hget_h2 0 (by omega)
    · simpa [oscVal] using hget_h2 1 (by omega)
    · simpa [oscVal] using hget_h2 2 (by omega)
  have hb_mem : b ∈ scanLocalFractals h2 := by
    have hv3 := oscVal_end3 p₀ p₁ p₂ p₃ m
    have hv4 : oscVal p₀ p₁ p₂ p₃ m (2 * m + 3 + 1) = p₃ := by
      rw [show 2 * m + 3 + 1 = 2 * m + 4 by omega]; exact oscVal_end4 p₀ p₁ p₂ p₃ m
    have hv5 : oscVal p₀ p₁ p₂ p₃ m (2 * m + 3 + 2) = p₂ := by
      rw [show 2 * m + 3 + 2 = 2 * m + 5 by omega]; exact oscVal_end5 p₀ p₁ p₂ p₃ m
    apply mem_scanLocalFractals_of_getElem? h2 (k := 2 * m + 3)
    · simpa [hv3] using hget_h2 (2 * m + 3) (by omega)
    · simpa [hv4] using hget_h2 (2 * m + 3 + 1) (by omega)
    · simpa [hv5] using hget_h2 (2 * m + 3 + 2) (by omega)
  have ha_range : a.range = ⟨p₀, p₁, le_of_lt h01⟩ := by
    simp only [a, LocalFractal.range, hullInterval, mkPtMerged, MergedBar.singleton, mkPt,
      List.foldl_cons, List.foldl_nil]
    rw [bar_eq_iff]
    exact ⟨by simp [min_eq_left (le_of_lt h01)], by simp [max_eq_right (le_of_lt h01)]⟩
  have hb_range : b.range = ⟨p₂, p₃, le_of_lt h23⟩ := by
    simp only [b, LocalFractal.range, hullInterval, mkPtMerged, MergedBar.singleton, mkPt,
      List.foldl_cons, List.foldl_nil]
    rw [bar_eq_iff]
    exact ⟨by simp [min_eq_right (le_of_lt h23)], by simp [max_eq_left (le_of_lt h23)]⟩
  have hvp_ab : ValidPenPair r h2 a b := by
    have hspan_m : r.minMergedSpan ≤ 2 * m + 3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_hi
    have hspan_r : r.minRawSpan + 1 ≤ 2 * m + 3 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_hi
    refine ⟨by simp [a, b], by simp [a, b],
      by simp [a, b, LocalFractal.center]; omega,
      by simp [a, b, LocalFractal.extremeAt, mkPtMerged, MergedBar.singleton]; omega,
      by simp [a, b, mkPtMerged, MergedBar.singleton, mkPt_strictUp_iff, lt_trans h01 (lt_trans h12 h23)],
      fun _ => by simp [a, ha_range, hb_range, Bar.strictUp, lt_trans h01 h12, lt_trans h12 h23],
      ?_⟩
    rw [List.all_eq_true]
    intro k hk
    obtain ⟨idx, hidx, hgetk⟩ := List.getElem_of_mem hk
    have hget2 : h2[a.center + idx]? = some k := by
      have h1' : ((h2.drop a.center).take (b.center - a.center + 1))[idx]? = some k := by
        rw [List.getElem?_eq_getElem hidx, hgetk]
      rw [List.getElem?_take_of_lt (lt_of_lt_of_le hidx (List.length_take_le _ _)),
        List.getElem?_drop] at h1'
      exact h1'
    have hlt_idx : a.center + idx < 2 * m + 6 := by
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hget2
      cases hget2
    rw [hget_h2 (a.center + idx) hlt_idx] at hget2
    have hk_eq : k = mkPtMerged (oscVal p₀ p₁ p₂ p₃ m (a.center + idx)) (a.center + idx) :=
      (Option.some.inj hget2).symm
    have hbd := oscVal_bounds h01 h12 h23 m (a.center + idx)
    have h03 : p₀ < p₃ := lt_trans h01 (lt_trans h12 h23)
    simp only [hk_eq, mkPtMerged, MergedBar.singleton, mkPt, a, b, LocalFractal.extreme,
      min_eq_left (le_of_lt h03), max_eq_right (le_of_lt h03), Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hbd.1, hbd.2.1⟩
  have hno_down : ∀ u v, u ∈ scanLocalFractals h2 → v ∈ scanLocalFractals h2 →
      ValidPenPair r h2 u v → v.kind ≠ .bottom := by
    intro u v hu hv hvp hvk
    have huk : u.kind = .top := by
      cases h : u.kind
      · rfl
      · exact absurd (h.trans hvk.symm) hvp.1
    have hu_p := osc_fractal_props h01 h12 h23 m hu
    have hv_p := osc_fractal_props h01 h12 h23 m hv
    have hu_ge : 2 ≤ u.first := by
      rcases hu_p.2.2.2.2 huk with ⟨heq, _⟩ | ⟨hge, _, _⟩ <;> omega
    have hv_le : v.first ≤ 2 * m + 1 := by
      rcases hv_p.2.2.2.1 hvk with ⟨heq, _⟩ | ⟨_, hle, _, _⟩
      · have := hvp.2.1; omega
      · exact hle
    have hdiff_lt : v.first - u.first < S := by omega
    have h1 := hvp.2.1
    have h2' := hvp.2.2.1
    have h3 := hvp.2.2.2.1
    rw [hu_p.2.1, hv_p.2.1] at h3
    simp only [LocalFractal.center] at h2' h3
    omega
  set pivs := penPivots r h2 tie
  have hdecomp := Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r h2 tie
  have hsub : pivs.Sublist (scanLocalFractals h2) := hdecomp.1
  have hch : pivs.IsChain (ValidPenPair r h2) := hdecomp.2.1
  have hne : pivs ≠ [] := by
    intro hnil
    have hemp := hdecomp.2.2.1 (by simp [pivs, hnil])
    have : scanLocalFractals h2 = [] := List.isEmpty_iff.mp hemp
    rw [this] at ha_mem
    simp at ha_mem
  have hsat : penChoicesSaturated r h2 (scanLocalFractals h2) none pivs = true := hdecomp.2.2.2.1
  have hundom : penChainUndominated r h2 (scanLocalFractals h2) pivs = true := hdecomp.2.2.2.2
  have hpivs_eq : ∃ u, pivs = [u, b] := by
    rcases hp : pivs with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩
    · exact absurd hp hne
    · exfalso
      have hu_mem : u ∈ scanLocalFractals h2 := hsub.subset (by simp [hp])
      have hu_p := osc_fractal_props h01 h12 h23 m hu_mem
      rw [hp] at hsat hundom
      by_cases hua : u.kind = .bottom ∧ u.extreme = p₀
      · have hce : (scanLocalFractals h2).any (fun x =>
            (decide (x.kind = u.kind) && decide (x.extreme = u.extreme)) &&
            Option.all (fun y => decide (ValidPenPair r h2 y x)) none &&
            (scanLocalFractals h2).any (fun y => decide (ValidPenPair r h2 x y))) = false := by
          simp only [penChoicesSaturated, Bool.and_eq_true, Bool.not_eq_true',
            Bool.or_eq_false_iff, Option.isNone_none, List.head?_nil, Bool.true_and] at hsat
          exact hsat.1.1.1.2
        have htrue : (scanLocalFractals h2).any (fun x =>
            (decide (x.kind = u.kind) && decide (x.extreme = u.extreme)) &&
            Option.all (fun y => decide (ValidPenPair r h2 y x)) none &&
            (scanLocalFractals h2).any (fun y => decide (ValidPenPair r h2 x y))) = true := by
          rw [List.any_eq_true]
          refine ⟨a, ha_mem, ?_⟩
          simp only [Bool.and_eq_true, Option.all_none, and_true, decide_eq_true_eq,
            List.any_eq_true]
          refine ⟨⟨by simp [a, hua.1], by rw [hua.2]; simp [a, LocalFractal.extreme, mkPtMerged, MergedBar.singleton, mkPt]⟩,
            b, hb_mem, hvp_ab⟩
        exact Bool.false_ne_true (hce.symm.trans htrue)
      · by_cases hub : u.kind = .top ∧ u.extreme = p₃
        · have hce : (scanLocalFractals h2).any (fun x =>
              (decide (x.kind = u.kind) && decide (x.extreme = u.extreme)) &&
              Option.all (fun y => decide (ValidPenPair r h2 x y)) ([] : List (LocalFractal P)).head? &&
              (scanLocalFractals h2).any (fun y => decide (ValidPenPair r h2 y x))) = false := by
            simp only [penChoicesSaturated, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff, Option.isNone_none, Bool.true_and] at hsat
            exact hsat.1.1.1.1
          have htrue : (scanLocalFractals h2).any (fun x =>
              (decide (x.kind = u.kind) && decide (x.extreme = u.extreme)) &&
              Option.all (fun y => decide (ValidPenPair r h2 x y)) ([] : List (LocalFractal P)).head? &&
              (scanLocalFractals h2).any (fun y => decide (ValidPenPair r h2 y x))) = true := by
            rw [List.any_eq_true]
            refine ⟨b, hb_mem, ?_⟩
            simp only [List.head?_nil, Option.all_none, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, List.any_eq_true]
            refine ⟨⟨by simp [b, hub.1], by rw [hub.2]; simp [b, LocalFractal.extreme, mkPtMerged, MergedBar.singleton, mkPt]⟩,
              a, ha_mem, hvp_ab⟩
          exact Bool.false_ne_true (hce.symm.trans htrue)
        · have hnd : ((scanLocalFractals h2).any fun x => (scanLocalFractals h2).any fun y =>
              decide (ValidPenPair r h2 x y) &&
              ([u].all fun c => decide (c.kind ≠ x.kind) ||
                if c.kind = .top then decide (c.extreme < x.extreme) else decide (x.extreme < c.extreme)) &&
              ([u].all fun c => decide (c.kind ≠ y.kind) ||
                if c.kind = .top then decide (c.extreme < y.extreme) else decide (y.extreme < c.extreme))) = false := by
            simpa [penChainUndominated] using hundom
          have htrue : ((scanLocalFractals h2).any fun x => (scanLocalFractals h2).any fun y =>
              decide (ValidPenPair r h2 x y) &&
              ([u].all fun c => decide (c.kind ≠ x.kind) ||
                if c.kind = .top then decide (c.extreme < x.extreme) else decide (x.extreme < c.extreme)) &&
              ([u].all fun c => decide (c.kind ≠ y.kind) ||
                if c.kind = .top then decide (c.extreme < y.extreme) else decide (y.extreme < c.extreme))) = true := by
            rw [List.any_eq_true]
            refine ⟨a, ha_mem, List.any_eq_true.mpr ⟨b, hb_mem, ?_⟩⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil,
              Bool.and_true, Bool.or_eq_true]
            refine ⟨⟨hvp_ab, ?_⟩, ?_⟩
            · cases huk : u.kind with
              | top => left; simp [a]
              | bottom =>
                right
                have hu1 : u.extreme = p₁ := by
                  rcases hu_p.2.2.2.1 huk with ⟨_, heq⟩ | ⟨_, _, heq, _⟩
                  · exact absurd ⟨huk, heq⟩ hua
                  · exact heq
                simp only [reduceCtorEq, ↓reduceIte, decide_eq_true_eq]
                rw [hu1]
                simpa [a, LocalFractal.extreme, mkPtMerged, MergedBar.singleton, mkPt] using h01
            · cases huk : u.kind with
              | bottom => left; simp [b]
              | top =>
                right
                have hu2 : u.extreme = p₂ := by
                  rcases hu_p.2.2.2.2 huk with ⟨_, heq⟩ | ⟨_, _, heq⟩
                  · exact absurd ⟨huk, heq⟩ hub
                  · exact heq
                simp only [↓reduceIte, decide_eq_true_eq]
                rw [hu2]
                simpa [b, LocalFractal.extreme, mkPtMerged, MergedBar.singleton, mkPt] using h23
          exact Bool.false_ne_true (hnd.symm.trans htrue)
    · have hu_mem : u ∈ scanLocalFractals h2 := hsub.subset (by simp [hp])
      have hv_mem : v ∈ scanLocalFractals h2 := hsub.subset (by simp [hp])
      rw [hp] at hch hsat
      have huv : ValidPenPair r h2 u v := (List.isChain_cons_cons.mp hch).1
      have hvk : v.kind = .top := by
        cases h : v.kind with
        | top => rfl
        | bottom => exact absurd h (hno_down u v hu_mem hv_mem huv)
      have huk : u.kind = .bottom := by
        cases h : u.kind
        · exact absurd (h.trans hvk.symm) huv.1
        · rfl
      have hv_p := osc_fractal_props h01 h12 h23 m hv_mem
      have hu_p := osc_fractal_props h01 h12 h23 m hu_mem
      rcases hv_p.2.2.2.2 hvk with ⟨hv_first, _⟩ | ⟨_, hv_le, hv_ext⟩
      · have hv_eq_b : v = b := localFractal_eq_of_first_eq h2 hv_mem hb_mem hv_first
        exact ⟨u, by rw [hv_eq_b]⟩
      · exfalso
        have hvp_ub : ValidPenPair r h2 u b := by
          have hv_lt_b : v.first < b.first := by simp [b]; omega
          have hmid_ub : u.middle.range.strictUp b.middle.range := by
            have hu_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? h2 hu_mem).2.1
            have hu_lt : u.center < 2 * m + 6 := by simp [LocalFractal.center]; have := hu_p.1; omega
            rw [hget_h2 u.center hu_lt] at hu_get
            have hum : u.middle = mkPtMerged (oscVal p₀ p₁ p₂ p₃ m u.center) u.center :=
              (Option.some.inj hu_get).symm
            have hu_ext_lt : oscVal p₀ p₁ p₂ p₃ m u.center < p₃ := by
              rw [← hu_p.2.2.1]
              rcases hu_p.2.2.2.1 huk with ⟨_, heq⟩ | ⟨_, _, heq, _⟩
              · rw [heq]; exact lt_trans h01 (lt_trans h12 h23)
              · rw [heq]; exact lt_trans h12 h23
            simp [hum, b, mkPtMerged, MergedBar.singleton, mkPt_strictUp_iff, hu_ext_lt]
          have hfr_ub : u.range.strictUp b.range := by
            rcases hu_p.2.2.2.1 huk with ⟨hu0, _⟩ | ⟨_, _, _, hu_rng⟩
            · have hu_eq_a : u = a := localFractal_eq_of_first_eq h2 hu_mem ha_mem hu0
              rw [hu_eq_a, ha_range, hb_range]
              exact ⟨lt_trans h01 h12, lt_trans h12 h23⟩
            · rw [hu_rng, hb_range]
              exact ⟨h12, h23⟩
          refine ⟨by simp [huk, b], by have := huv.2.1; omega,
            by have := huv.2.2.1; simp only [LocalFractal.center] at *; omega,
            by have := huv.2.2.2.1; rw [hu_p.2.1, hv_p.2.1] at this;
               have hb_ea : b.extremeAt = b.center := by simp [b, LocalFractal.extremeAt, LocalFractal.center, mkPtMerged, MergedBar.singleton];
               rw [hu_p.2.1, hb_ea]; simp only [LocalFractal.center] at *; omega,
            by simpa [huk] using hmid_ub,
            fun _ => by simpa [huk] using hfr_ub,
            ?_⟩
          rw [List.all_eq_true]
          intro k hk
          obtain ⟨idx, hidx, hgetk⟩ := List.getElem_of_mem hk
          have hget2 : h2[u.center + idx]? = some k := by
            have h1' : ((h2.drop u.center).take (b.center - u.center + 1))[idx]? = some k := by
              rw [List.getElem?_eq_getElem hidx, hgetk]
            rw [List.getElem?_take_of_lt (lt_of_lt_of_le hidx (List.length_take_le _ _)),
              List.getElem?_drop] at h1'
            exact h1'
          have hlt_idx : u.center + idx < 2 * m + 6 := by
            by_contra h
            rw [List.getElem?_eq_none (by omega)] at hget2
            cases hget2
          rw [hget_h2 (u.center + idx) hlt_idx] at hget2
          have hk_eq : k = mkPtMerged (oscVal p₀ p₁ p₂ p₃ m (u.center + idx)) (u.center + idx) :=
            (Option.some.inj hget2).symm
          have hbd := oscVal_bounds h01 h12 h23 m (u.center + idx)
          have hb_ext : b.extreme = p₃ := by simp [b, LocalFractal.extreme, mkPtMerged, MergedBar.singleton, mkPt]
          rcases hu_p.2.2.2.1 huk with ⟨_, hue⟩ | ⟨hu3, _, hue, _⟩
          · have h03 : p₀ < p₃ := lt_trans h01 (lt_trans h12 h23)
            simp only [hk_eq, mkPtMerged, MergedBar.singleton, mkPt, hue, hb_ext,
              min_eq_left (le_of_lt h03), max_eq_right (le_of_lt h03), Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hbd.1, hbd.2.1⟩
          · have h13 : p₁ < p₃ := lt_trans h12 h23
            simp only [hk_eq, mkPtMerged, MergedBar.singleton, mkPt, hue, hb_ext,
              min_eq_left (le_of_lt h13), max_eq_right (le_of_lt h13), Bool.and_eq_true, decide_eq_true_eq]
            have hge2 : u.center + idx ≥ 2 := by simp [LocalFractal.center]; omega
            exact ⟨hbd.2.2.1 hge2, hbd.2.1⟩
        have hdom_v : (scanLocalFractals h2).any (fun x =>
            decide (x.kind = v.kind) &&
            (if v.kind = .top then decide (v.extreme < x.extreme) else decide (x.extreme < v.extreme)) &&
            Option.all (fun y => decide (ValidPenPair r h2 y x)) (some u) &&
            Option.all (fun y => decide (ValidPenPair r h2 x y)) ([] : List (LocalFractal P)).head?) = false := by
          simp only [penChoicesSaturated, Bool.and_eq_true, Bool.not_eq_true'] at hsat
          exact hsat.2.1.1.2
        have htrue : (scanLocalFractals h2).any (fun x =>
            decide (x.kind = v.kind) &&
            (if v.kind = .top then decide (v.extreme < x.extreme) else decide (x.extreme < v.extreme)) &&
            Option.all (fun y => decide (ValidPenPair r h2 y x)) (some u) &&
            Option.all (fun y => decide (ValidPenPair r h2 x y)) ([] : List (LocalFractal P)).head?) = true := by
          rw [List.any_eq_true]
          refine ⟨b, hb_mem, ?_⟩
          have hb_ext : b.extreme = p₃ := by simp [b, LocalFractal.extreme, mkPtMerged, MergedBar.singleton, mkPt]
          simp only [List.head?_nil, Option.all_none, Bool.and_true, Option.all_some,
            Bool.and_eq_true, decide_eq_true_eq, hvk, ↓reduceIte, hv_ext, hb_ext]
          exact ⟨⟨by simp [b], h23⟩, hvp_ub⟩
        exact Bool.false_ne_true (hdom_v.symm.trans htrue)
    · exfalso
      have hu_mem : u ∈ scanLocalFractals h2 := hsub.subset (by simp [hp])
      have hv_mem : v ∈ scanLocalFractals h2 := hsub.subset (by simp [hp])
      have hw_mem : w ∈ scanLocalFractals h2 := hsub.subset (by simp [hp])
      rw [hp] at hch
      have huv := (List.isChain_cons_cons.mp hch).1
      have hvw := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
      cases hvk : v.kind with
      | bottom => exact hno_down u v hu_mem hv_mem huv hvk
      | top =>
        have hwk : w.kind = .bottom := by
          cases h : w.kind
          · exact absurd (hvk.trans h.symm) hvw.1
          · rfl
        exact hno_down v w hv_mem hw_mem hvw hwk
  obtain ⟨u, hpivs_ub⟩ := hpivs_eq
  have h2_some : (fm32MergedPenEndingAt r tie h2 (2 * m + 4)).isSome = true := by
    have hch_ub : ([u, b] : List (LocalFractal P)).IsChain (ValidPenPair r h2) := by
      rw [← hpivs_ub]; exact hch
    have hub : ValidPenPair r h2 u b := (List.isChain_cons_cons.mp hch_ub).1
    have hsep : u.kind ≠ b.kind ∧ u.first + 3 ≤ b.first := ⟨hub.1, hub.2.1⟩
    have hpp : parsePens r h2 tie = [⟨⟨u, none, by simp⟩, ⟨b, some u, by simpa using hsep⟩, rfl⟩] := by
      simp [parsePens, pivs, hpivs_ub, connectPivots, hsep]
    simp [fm32MergedPenEndingAt, hpp, b, LocalFractal.center]
  have h1_none : (fm32MergedPenEndingAt r tie h1 (2 * m + 4)).isSome = false := by
    have hfind_none : fm32MergedPenEndingAt r tie h1 (2 * m + 4) = none := by
      unfold fm32MergedPenEndingAt
      rw [List.find?_eq_none]
      intro q hq
      have hstop_mem : q.stop.pivot ∈ penPivots r h1 tie := by
        have hgen : ∀ (a : RetainedFractal P) (fs : List (LocalFractal P)) (p : Pen P),
            p ∈ connectPivots a fs → p.stop.pivot ∈ fs := by
          intro a fs
          induction fs generalizing a with
          | nil => simp [connectPivots]
          | cons f rest ih =>
            intro p hp
            simp only [connectPivots] at hp
            split_ifs at hp with hsep
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih _ _ hp')
            · simp at hp
        unfold parsePens at hq
        cases hp1 : penPivots r h1 tie with
        | nil => rw [hp1] at hq; simp at hq
        | cons f fs =>
          rw [hp1] at hq
          exact List.mem_cons_of_mem _ (hgen _ fs q hq)
      have hsub1 := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r h1 tie).1
      have hscan_mem := hsub1.subset hstop_mem
      have hr_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? h1 hscan_mem).2.2
      have hlt : q.stop.pivot.first + 2 < h1.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hr_get
        cases hr_get
      simp only [LocalFractal.center, beq_iff_eq]
      omega
    simp [hfind_none]
  have hg1 := hg h1 (2 * m + 4) (by omega) hfree1
  have hg2 := hg h2 (2 * m + 4) (by omega) hfree2
  have heq_bar : h1[2 * m + 4]'(by omega) = h2[2 * m + 4]'(by omega) := by
    simp [h1]
  rw [heq_bar, h1_none] at hg1
  rw [h2_some] at hg2
  exact Bool.false_ne_true (hg1.symm.trans hg2)

end

end Chan.Proofs.PenBasics
