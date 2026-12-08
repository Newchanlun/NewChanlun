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

/-! ## 私有辅助引理：全相邻成笔子类（第 2 项正向与第 7 项第二组） -/

private theorem scanFractalsFrom_append_tail_ge (i : Nat) (xs ys : List (MergedBar P)) :
    ∃ tail, scanFractalsFrom i (xs ++ ys) = scanFractalsFrom i xs ++ tail ∧
      ∀ f ∈ tail, i + xs.length ≤ f.first + 2 := by
  induction xs generalizing i with
  | nil =>
    refine ⟨scanFractalsFrom i ys, by simp [scanFractalsFrom], ?_⟩
    intro f hf
    have hge := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i ys).2 f hf
    simp only [List.length_nil]
    omega
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨scanFractalsFrom i (a :: ys), by simp [scanFractalsFrom], ?_⟩
      intro f hf
      have hge := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i (a :: ys)).2 f hf
      simp only [List.length_singleton]
      omega
    | cons b rest' =>
      cases rest' with
      | nil =>
        refine ⟨scanFractalsFrom i (a :: b :: ys), by simp [scanFractalsFrom], ?_⟩
        intro f hf
        have hge := (Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec i (a :: b :: ys)).2 f hf
        simp only [List.length_cons, List.length_nil]
        omega
      | cons c rest'' =>
        obtain ⟨tail, htail_eq, htail_ge⟩ := ih (i + 1)
        refine ⟨tail, ?_, ?_⟩
        · simp only [List.cons_append, scanFractalsFrom]
          split
          · exact congrArg (_ :: ·) htail_eq
          · exact congrArg (_ :: ·) htail_eq
          · exact htail_eq
        · intro f hf
          have h := htail_ge f hf
          simp only [List.length_cons] at h ⊢
          omega

private theorem scanLocalFractals_append_tail_ge (xs ys : List (MergedBar P)) :
    ∃ tail, scanLocalFractals (xs ++ ys) = scanLocalFractals xs ++ tail ∧
      ∀ f ∈ tail, xs.length ≤ f.first + 2 := by
  simpa [scanLocalFractals] using scanFractalsFrom_append_tail_ge 0 xs ys

private theorem validPenPair_append_iff (r : PenRule) (xs ys : List (MergedBar P))
    {a b : LocalFractal P} (ha : a ∈ scanLocalFractals xs) (hb : b ∈ scanLocalFractals xs) :
    ValidPenPair r (xs ++ ys) a b ↔ ValidPenPair r xs a b := by
  have hb_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? xs hb).2.2
  have ha_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? xs ha).2.2
  have hb_lt : b.first + 2 < xs.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hb_get
    cases hb_get
  have ha_lt : a.first + 2 < xs.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha_get
    cases ha_get
  have hslice : ((xs ++ ys).drop a.center).take (b.center - a.center + 1) =
      (xs.drop a.center).take (b.center - a.center + 1) := by
    have hle : a.center + (b.center - a.center + 1) ≤ xs.length := by
      simp only [LocalFractal.center]; omega
    rw [List.drop_append_of_le_length (by simp only [LocalFractal.center]; omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  simp only [ValidPenPair, hslice]

private theorem isChain_append_left {α : Type*} {R : α → α → Prop} {u v : List α}
    (h : (u ++ v).IsChain R) : u.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  have h' := h i (by simp; omega)
  simpa [List.getElem_append_left (by omega : i < u.length),
    List.getElem_append_left hi] using h'

private theorem fm32AllAdjValid_prefix (r : PenRule) (xs ys : History (MergedBar P))
    (hvalid : fm32AllAdjValid r (xs ++ ys)) :
    fm32AllAdjValid r xs := by
  refine ⟨isChain_append_left hvalid.1, ?_⟩
  obtain ⟨tail, htail_eq, _⟩ := scanLocalFractals_append_tail_ge xs ys
  have hch_all := hvalid.2
  rw [htail_eq] at hch_all
  have hch_xs := isChain_append_left hch_all
  rw [List.isChain_iff_getElem] at hch_xs ⊢
  intro i hi
  have ha_mem : (scanLocalFractals xs)[i]'(by omega) ∈ scanLocalFractals xs := List.getElem_mem _
  have hb_mem : (scanLocalFractals xs)[i + 1]'hi ∈ scanLocalFractals xs := List.getElem_mem _
  exact (validPenPair_append_iff r xs ys ha_mem hb_mem).mp (hch_xs i hi)

private theorem connectPivots_append_of_isChain (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (u v : List (LocalFractal P))
    (hch : (a.pivot :: (u ++ v)).IsChain (ValidPenPair r bars)) :
    ∃ pTail, connectPivots a (u ++ v) = connectPivots a u ++ pTail ∧
      (∀ q ∈ pTail, q.stop.pivot ∈ v) ∧
      (connectPivots a u).length = u.length := by
  induction u generalizing a with
  | nil =>
    refine ⟨connectPivots a v, by simp [connectPivots], ?_, by simp [connectPivots]⟩
    intro q hq
    have hgen : ∀ (x : RetainedFractal P) (fs : List (LocalFractal P)) (p : Pen P),
        p ∈ connectPivots x fs → p.stop.pivot ∈ fs := by
      intro x fs
      induction fs generalizing x with
      | nil => simp [connectPivots]
      | cons f rest ih' =>
        intro p hp
        simp only [connectPivots] at hp
        split_ifs at hp with hsep
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih' _ _ hp')
        · simp at hp
    exact hgen a v q hq
  | cons b u' ih =>
    simp only [List.cons_append] at hch ⊢
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
    have hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first := ⟨hab.1, hab.2.1⟩
    let next : RetainedFractal P := ⟨b, some a.pivot, by simpa using hsep⟩
    obtain ⟨pTail, hteq, htmem, htlen⟩ := ih next hrest
    refine ⟨pTail, ?_, htmem, ?_⟩
    · rw [connectPivots, dite_eq_left hsep, connectPivots, dite_eq_left hsep]
      dsimp only
      exact congrArg (_ :: ·) hteq
    · rw [connectPivots, dite_eq_left hsep]
      dsimp only
      simp only [List.length_cons]
      exact congrArg (· + 1) htlen

private theorem connectPivots_map_stop (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (fs : List (LocalFractal P))
    (hch : (a.pivot :: fs).IsChain (ValidPenPair r bars)) :
    (connectPivots a fs).map (fun q => q.stop.pivot) = fs := by
  induction fs generalizing a with
  | nil => simp [connectPivots]
  | cons b rest ih =>
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
    have hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first := ⟨hab.1, hab.2.1⟩
    rw [connectPivots, dite_eq_left hsep, List.map_cons]
    exact congrArg (b :: ·) (ih ⟨b, some a.pivot, by simpa using hsep⟩ hrest)

private theorem parsePens_map_stop (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    (parsePens r bars tie).map (fun q => q.stop.pivot) = (penPivots r bars tie).tail := by
  unfold parsePens
  have hch := Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bars tie
  cases hp : penPivots r bars tie with
  | nil => simp
  | cons f fs =>
    rw [hp] at hch
    exact connectPivots_map_stop r bars ⟨f, none, by simp⟩ fs hch

private theorem connectPivots_dropLast_of_isChain (r : PenRule) (bars : List (MergedBar P))
    (a : RetainedFractal P) (fs : List (LocalFractal P))
    (hch : (a.pivot :: fs).IsChain (ValidPenPair r bars)) :
    (connectPivots a fs).dropLast = connectPivots a fs.dropLast := by
  induction fs generalizing a with
  | nil => simp [connectPivots]
  | cons b rest ih =>
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hch
    have hsep : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first := ⟨hab.1, hab.2.1⟩
    cases rest with
    | nil =>
      rw [connectPivots, dite_eq_left hsep]
      dsimp only
      simp [connectPivots]
    | cons c rest' =>
      obtain ⟨hbc, hrest'⟩ := List.isChain_cons_cons.mp hrest
      have hsep2 : b.kind ≠ c.kind ∧ b.first + 3 ≤ c.first := ⟨hbc.1, hbc.2.1⟩
      have hne : connectPivots ⟨b, some a.pivot, by simpa using hsep⟩ (c :: rest') ≠ [] := by
        rw [connectPivots, dite_eq_left hsep2]
        exact List.cons_ne_nil _ _
      rw [connectPivots, dite_eq_left hsep, List.dropLast_cons_of_ne_nil (List.cons_ne_nil c rest'),
        connectPivots, dite_eq_left hsep]
      dsimp only
      rw [List.dropLast_cons_of_ne_nil hne]
      exact congrArg (_ :: ·) (ih ⟨b, some a.pivot, by simpa using hsep⟩ hrest)

private theorem merged_allAdj_parsePens_decomp (r : PenRule) (tie : PenTiePolicy)
    (xs ys : History (MergedBar P)) (hvalid : fm32AllAdjValid r (xs ++ ys)) :
    ∃ pTail, parsePens r (xs ++ ys) tie = parsePens r xs tie ++ pTail ∧
      ∀ q ∈ pTail, xs.length ≤ q.stop.pivot.first + 2 := by
  have hvalid_xs := fm32AllAdjValid_prefix r xs ys hvalid
  have hp_all : penPivots r (xs ++ ys) tie = scanLocalFractals (xs ++ ys) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r (xs ++ ys)
      hvalid.1 hvalid.2).2.2.2 tie
  have hp_xs : penPivots r xs tie = scanLocalFractals xs :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r xs
      hvalid_xs.1 hvalid_xs.2).2.2.2 tie
  obtain ⟨fTail, hfTail_eq, hfTail_ge⟩ := scanLocalFractals_append_tail_ge xs ys
  have hch_all := hvalid.2
  rw [hfTail_eq] at hch_all
  unfold parsePens
  rw [hp_all, hp_xs, hfTail_eq]
  generalize scanLocalFractals xs = sxs at hch_all ⊢
  cases sxs with
  | nil =>
    rw [List.nil_append] at hch_all ⊢
    refine ⟨match fTail with | [] => [] | f :: fs => connectPivots ⟨f, none, by simp⟩ fs,
      by cases fTail <;> rfl, ?_⟩
    intro q hq
    cases fTail with
    | nil => simp at hq
    | cons f fs =>
      have hmap := connectPivots_map_stop r (xs ++ ys) ⟨f, none, by simp⟩ fs hch_all
      have hmem_fs : q.stop.pivot ∈ fs := by
        rw [← hmap]
        exact List.mem_map_of_mem hq
      exact hfTail_ge q.stop.pivot (List.mem_cons_of_mem _ hmem_fs)
  | cons f fs =>
    rw [List.cons_append] at hch_all
    obtain ⟨pTail, hpeq, hpmem, _⟩ := connectPivots_append_of_isChain r (xs ++ ys)
      ⟨f, none, by simp⟩ fs fTail hch_all
    exact ⟨pTail, by simpa using hpeq, fun q hq => hfTail_ge q.stop.pivot (hpmem q hq)⟩

private theorem klineNormalize_dropLast_prefix_dropLast (policy : InitIncludePolicy)
    (xs ys : List (Bar P)) :
    (klineNormalize policy xs).dropLast <+: (klineNormalize policy (xs ++ ys)).dropLast := by
  cases xs with
  | nil => simp [klineNormalize]
  | cons x rest =>
    obtain ⟨tail, htail⟩ := Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix policy (x :: rest) ys
    have hlen_mono := Chan.Proofs.KlineBasics.klineNormalize_length_mono policy (x :: rest) ys
    have hne : klineNormalize policy (x :: rest) ≠ [] := by
      intro hnil
      exact List.cons_ne_nil x rest ((Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff policy _).mp hnil)
    have htail_ne : tail ≠ [] := by
      intro htnil
      rw [htnil, List.append_nil] at htail
      have hlen_eq := congrArg List.length htail
      simp only [List.length_dropLast] at hlen_eq
      have hpos : 0 < (klineNormalize policy (x :: rest)).length := List.length_pos_iff.mpr hne
      omega
    refine ⟨tail.dropLast, ?_⟩
    rw [← htail, List.dropLast_append_of_ne_nil htail_ne]

private theorem mergePair_preserves_dir_and_mono (d : Dir) (prev a b : MergedBar P)
    (halign : match d with
      | .up => prev.range.strictUp a.range
      | .down => prev.range.strictDown a.range) :
    (match d with
      | .up => prev.range.strictUp (mergePair d a b).range ∧
          a.range.lo ≤ (mergePair d a b).range.lo ∧ a.range.hi ≤ (mergePair d a b).range.hi
      | .down => prev.range.strictDown (mergePair d a b).range ∧
          (mergePair d a b).range.lo ≤ a.range.lo ∧ (mergePair d a b).range.hi ≤ a.range.hi) := by
  cases d with
  | up =>
    simp only [mergePair, Bar.strictUp] at halign ⊢
    refine ⟨⟨lt_of_lt_of_le halign.1 (le_max_left _ _), lt_of_lt_of_le halign.2 (le_max_left _ _)⟩,
      le_max_left _ _, le_max_left _ _⟩
  | down =>
    simp only [mergePair, Bar.strictDown, Bar.strictUp] at halign ⊢
    refine ⟨⟨lt_of_le_of_lt (min_le_left _ _) halign.1, lt_of_le_of_lt (min_le_left _ _) halign.2⟩,
      min_le_left _ _, min_le_left _ _⟩

private theorem klineNormalize_snoc_inclusion_rel (policy : InitIncludePolicy)
    (xs : List (Bar P)) (b : Bar P) (a : MergedBar P)
    (ha : (klineNormalize policy xs).getLast? = some a) :
    let d := Chan.Proofs.KlineBasics.lastDir policy (klineNormalize policy xs)
    let a' := mergePair d a (MergedBar.singleton b xs.length)
    ∀ prev, (klineNormalize policy xs).dropLast.getLast? = some prev →
      (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
      (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range) ∧
      (prev.range.strictUp a.range → a.range.lo ≤ a'.range.lo ∧ a.range.hi ≤ a'.range.hi) ∧
      (prev.range.strictDown a.range → a'.range.lo ≤ a.range.lo ∧ a'.range.hi ≤ a.range.hi) := by
  intro d a' prev hprev
  set L := klineNormalize policy xs
  have hL_ne : L ≠ [] := by
    intro hnil; rw [hnil] at ha; simp at ha
  have hL_eq : L = L.dropLast ++ [a] := by
    have hlast : L.getLast hL_ne = a := by
      rw [List.getLast?_eq_some_getLast hL_ne] at ha; exact Option.some.inj ha
    rw [← hlast]; exact (List.dropLast_append_getLast hL_ne).symm
  have hLd_ne : L.dropLast ≠ [] := by
    intro hnil; rw [hnil] at hprev; simp at hprev
  have hLd_eq : L.dropLast = L.dropLast.dropLast ++ [prev] := by
    have hlast : L.dropLast.getLast hLd_ne = prev := by
      rw [List.getLast?_eq_some_getLast hLd_ne] at hprev; exact Option.some.inj hprev
    rw [← hlast]; exact (List.dropLast_append_getLast hLd_ne).symm
  have hL2 : L = L.dropLast.dropLast ++ [prev, a] := by
    calc L = L.dropLast ++ [a] := hL_eq
      _ = (L.dropLast.dropLast ++ [prev]) ++ [a] := congrArg (· ++ [a]) hLd_eq
      _ = L.dropLast.dropLast ++ [prev, a] := by simp [List.append_assoc]
  have hL_rev : L.reverse = a :: prev :: L.dropLast.dropLast.reverse := by
    conv => lhs; rw [hL2]
    simp [List.reverse_append]
  have hadj : prev.range.strictUp a.range ∨ prev.range.strictDown a.range := by
    have hch : L.IsChain (fun u v => u.range.strictUp v.range ∨ u.range.strictDown v.range) :=
      Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict policy xs
    rw [hL2] at hch
    have hch2 := List.isChain_iff_getElem.mp hch L.dropLast.dropLast.length (by simp)
    simpa [List.getElem_append_right (le_refl _)] using hch2
  rcases hadj with hup | hdn
  · have hd : d = .up := by
      change Chan.Proofs.KlineBasics.lastDir policy L = .up
      rw [Chan.Proofs.KlineBasics.lastDir, hL_rev]
      simp [hup.2]
    have ha'_eq : a' = mergePair .up a (MergedBar.singleton b xs.length) := by simp [a', hd]
    have hm := mergePair_preserves_dir_and_mono .up prev a (MergedBar.singleton b xs.length) hup
    rw [← ha'_eq] at hm
    have hnd_a : ¬ prev.range.strictDown a.range := fun h => lt_asymm hup.1 h.1
    have hnd_a' : ¬ prev.range.strictDown a'.range := fun h => lt_asymm hm.1.1 h.1
    exact ⟨⟨fun _ => hm.1, fun _ => hup⟩, ⟨fun h => absurd h hnd_a, fun h => absurd h hnd_a'⟩,
      fun _ => ⟨hm.2.1, hm.2.2⟩, fun h => absurd h hnd_a⟩
  · have hd : d = .down := by
      have hnh : ¬ prev.range.hi < a.range.hi := not_lt.mpr (le_of_lt hdn.2)
      change Chan.Proofs.KlineBasics.lastDir policy L = .down
      rw [Chan.Proofs.KlineBasics.lastDir, hL_rev]
      simp [hnh]
    have ha'_eq : a' = mergePair .down a (MergedBar.singleton b xs.length) := by simp [a', hd]
    have hm := mergePair_preserves_dir_and_mono .down prev a (MergedBar.singleton b xs.length) hdn
    rw [← ha'_eq] at hm
    have hnu_a : ¬ prev.range.strictUp a.range := fun h => lt_asymm hdn.1 h.1
    have hnu_a' : ¬ prev.range.strictUp a'.range := fun h => lt_asymm hm.1.1 h.1
    exact ⟨⟨fun h => absurd h hnu_a, fun h => absurd h hnu_a'⟩, ⟨fun _ => hm.1, fun _ => hdn⟩,
      fun h => absurd h hnu_a, fun _ => ⟨hm.2.1, hm.2.2⟩⟩

private theorem klineNormalize_append_last_decomp (policy : InitIncludePolicy)
    (xs ys : List (Bar P)) (hxs : xs ≠ []) :
    ∃ (a a' : MergedBar P) (rest : List (MergedBar P)),
      klineNormalize policy xs = (klineNormalize policy xs).dropLast ++ [a] ∧
      klineNormalize policy (xs ++ ys) = (klineNormalize policy xs).dropLast ++ (a' :: rest) ∧
      xs.length - 1 ≤ a'.source.last ∧
      (∀ m ∈ rest, xs.length ≤ m.source.last) ∧
      (∀ prev, (klineNormalize policy xs).dropLast.getLast? = some prev →
        (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
        (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range) ∧
        (prev.range.strictUp a.range → a.range.lo ≤ a'.range.lo ∧ a.range.hi ≤ a'.range.hi) ∧
        (prev.range.strictDown a.range → a'.range.lo ≤ a.range.lo ∧ a'.range.hi ≤ a.range.hi)) := by
  induction ys generalizing xs with
  | nil =>
    set L := klineNormalize policy xs
    have hL_ne : L ≠ [] := fun hnil => hxs ((Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff policy xs).mp hnil)
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha; exact Option.some.inj ha
      rw [← hlast]; exact (List.dropLast_append_getLast hL_ne).symm
    have hsrc := Chan.Proofs.KlineBasics.klineNormalize_getLast_source policy xs a ha
    refine ⟨a, a, [], hL_eq, by simpa using hL_eq, by omega, (fun _ hm => nomatch hm),
      fun _ _ => ⟨Iff.rfl, Iff.rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
  | cons b bs ih =>
    set L := klineNormalize policy xs
    have hL_ne : L ≠ [] := fun hnil => hxs ((Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff policy xs).mp hnil)
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha; exact Option.some.inj ha
      rw [← hlast]; exact (List.dropLast_append_getLast hL_ne).symm
    have hsrc := Chan.Proofs.KlineBasics.klineNormalize_getLast_source policy xs a ha
    have happ : xs ++ b :: bs = (xs ++ [b]) ++ bs := by simp [List.append_assoc]
    have hxsb_ne : xs ++ [b] ≠ [] := by simp
    obtain ⟨a1, a', rest', hL1_eq, hL2_eq, ha'_ge, hrest'_ge, hdir'⟩ := ih (xs ++ [b]) hxsb_ne
    by_cases hinc : hasInclusion a.range b
    · have hsnoc := Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion policy xs b a ha hinc
      have hd_eq : (klineNormalize policy (xs ++ [b])).dropLast = L.dropLast := by
        rw [hsnoc]; simp [L]
      have ha1_eq : a1 = mergePair (Chan.Proofs.KlineBasics.lastDir policy L) a (MergedBar.singleton b xs.length) := by
        have hboth : L.dropLast ++ [a1] = L.dropLast ++
            [mergePair (Chan.Proofs.KlineBasics.lastDir policy L) a (MergedBar.singleton b xs.length)] := by
          calc L.dropLast ++ [a1]
              = (klineNormalize policy (xs ++ [b])).dropLast ++ [a1] := by rw [hd_eq]
            _ = klineNormalize policy (xs ++ [b]) := hL1_eq.symm
            _ = L.dropLast ++ [mergePair (Chan.Proofs.KlineBasics.lastDir policy L) a (MergedBar.singleton b xs.length)] := hsnoc
        exact List.singleton_inj.mp (List.append_cancel_left hboth)
      have hrel1 := klineNormalize_snoc_inclusion_rel policy xs b a ha
      refine ⟨a, a', rest', hL_eq, by rw [happ, hL2_eq, hd_eq], ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at ha'_ge; omega
      · intro m hm; have := hrest'_ge m hm; simp only [List.length_append, List.length_singleton] at this; omega
      · intro prev hprev
        have h1 := hrel1 prev hprev
        have h2 := hdir' prev (by rw [hd_eq]; exact hprev)
        rw [ha1_eq] at h2
        refine ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, ?_, ?_⟩
        · intro hup
          have m1 := h1.2.2.1 hup
          have m2 := h2.2.2.1 (h1.1.mp hup)
          exact ⟨le_trans m1.1 m2.1, le_trans m1.2 m2.2⟩
        · intro hdn
          have m1 := h1.2.2.2 hdn
          have m2 := h2.2.2.2 (h1.2.1.mp hdn)
          exact ⟨le_trans m2.1 m1.1, le_trans m2.2 m1.2⟩
    · have hsnoc := Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion policy xs b a ha hinc
      have hd_eq : (klineNormalize policy (xs ++ [b])).dropLast = L.dropLast ++ [a] := by
        rw [hsnoc, List.dropLast_concat]; exact hL_eq
      refine ⟨a, a, a' :: rest', hL_eq, by rw [happ, hL2_eq, hd_eq, List.append_assoc]; rfl,
        by omega, ?_,
        fun _ _ => ⟨Iff.rfl, Iff.rfl, fun _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [List.length_append, List.length_singleton] at ha'_ge; omega
      · have := hrest'_ge m hm'; simp only [List.length_append, List.length_singleton] at this; omega

private theorem scanFractalsFrom_append_last_rel (i : Nat) (pref : List (MergedBar P))
    (a a' : MergedBar P)
    (hrel : ∀ prev, pref.getLast? = some prev →
      (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
      (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range) ∧
      (prev.range.strictUp a.range → a.range.lo ≤ a'.range.lo ∧ a.range.hi ≤ a'.range.hi) ∧
      (prev.range.strictDown a.range → a'.range.lo ≤ a.range.lo ∧ a'.range.hi ≤ a.range.hi)) :
    List.Forall₂ (fun f₁ f₂ =>
      f₁.first = f₂.first ∧ f₁.left = f₂.left ∧ f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind ∧
      (f₁.first + 2 < i + pref.length → f₁ = f₂) ∧
      (f₁.kind = .top → f₂.range.lo ≤ f₁.range.lo ∧ f₁.range.hi = f₂.range.hi) ∧
      (f₁.kind = .bottom → f₁.range.lo = f₂.range.lo ∧ f₁.range.hi ≤ f₂.range.hi))
      (scanFractalsFrom i (pref ++ [a])) (scanFractalsFrom i (pref ++ [a'])) := by
  induction pref generalizing i with
  | nil => simp [scanFractalsFrom]
  | cons x xs ih =>
    cases xs with
    | nil => simp [scanFractalsFrom]
    | cons y rest =>
      cases rest with
      | nil =>
        have hprev : ([x, y] : List (MergedBar P)).getLast? = some y := rfl
        obtain ⟨hup, hdn, hmup, hmdn⟩ := hrel y hprev
        have hcl : classifyTriple x.range y.range a.range = classifyTriple x.range y.range a'.range := by
          unfold classifyTriple
          simp only [hup, hdn]
        simp only [List.cons_append, List.nil_append, scanFractalsFrom]
        split
        · rename_i h1
          have h2 : classifyTriple x.range y.range a'.range = some .top := hcl.symm.trans h1
          split
          · refine List.Forall₂.cons ?_ List.Forall₂.nil
            have hy_dn : y.range.strictDown a.range :=
              ((Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape _ _ _ .top).mp h1).2
            have hmono := hmdn hy_dn
            refine ⟨rfl, rfl, rfl, rfl, fun hlt => by simp at hlt, ?_, (fun h => nomatch h)⟩
            intro _
            have he1 := Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint
              (⟨i, x, y, a, .top, h1⟩ : LocalFractal P)
            have he2 := Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint
              (⟨i, x, y, a', .top, h2⟩ : LocalFractal P)
            simp only [LocalFractal.extreme] at he1 he2
            refine ⟨?_, he1.symm.trans he2⟩
            simp only [LocalFractal.range, hullInterval, List.foldl_cons, List.foldl_nil]
            exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) hmono.1)
          · rename_i heq; rw [h2] at heq; cases heq
          · rename_i hne1 _; exact absurd h2 hne1
        · rename_i h1
          have h2 : classifyTriple x.range y.range a'.range = some .bottom := hcl.symm.trans h1
          split
          · rename_i heq; rw [h2] at heq; cases heq
          · refine List.Forall₂.cons ?_ List.Forall₂.nil
            have hy_up : y.range.strictUp a.range :=
              ((Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape _ _ _ .bottom).mp h1).2
            have hmono := hmup hy_up
            refine ⟨rfl, rfl, rfl, rfl, fun hlt => by simp at hlt, (fun h => nomatch h), ?_⟩
            intro _
            have he1 := Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint
              (⟨i, x, y, a, .bottom, h1⟩ : LocalFractal P)
            have he2 := Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint
              (⟨i, x, y, a', .bottom, h2⟩ : LocalFractal P)
            simp only [LocalFractal.extreme] at he1 he2
            refine ⟨he1.symm.trans he2, ?_⟩
            simp only [LocalFractal.range, hullInterval, List.foldl_cons, List.foldl_nil]
            exact max_le (le_max_left _ _) (le_trans hmono.2 (le_max_right _ _))
          · rename_i _ hne2; exact absurd h2 hne2
        · rename_i hne1 hne2
          have hne1' : classifyTriple x.range y.range a'.range ≠ some .top := by rw [← hcl]; exact hne1
          have hne2' : classifyTriple x.range y.range a'.range ≠ some .bottom := by rw [← hcl]; exact hne2
          split
          · rename_i heq; exact absurd heq hne1'
          · rename_i heq; exact absurd heq hne2'
          · exact List.Forall₂.nil
      | cons z rest' =>
        have hrel' : ∀ prev, (y :: z :: rest').getLast? = some prev →
            (prev.range.strictUp a.range ↔ prev.range.strictUp a'.range) ∧
            (prev.range.strictDown a.range ↔ prev.range.strictDown a'.range) ∧
            (prev.range.strictUp a.range → a.range.lo ≤ a'.range.lo ∧ a.range.hi ≤ a'.range.hi) ∧
            (prev.range.strictDown a.range → a'.range.lo ≤ a.range.lo ∧ a'.range.hi ≤ a.range.hi) := by
          intro prev hprev
          exact hrel prev (by simpa using hprev)
        have hrec := ih (i + 1) hrel'
        have hrec' : List.Forall₂ (fun f₁ f₂ =>
            f₁.first = f₂.first ∧ f₁.left = f₂.left ∧ f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind ∧
            (f₁.first + 2 < i + (x :: y :: z :: rest').length → f₁ = f₂) ∧
            (f₁.kind = .top → f₂.range.lo ≤ f₁.range.lo ∧ f₁.range.hi = f₂.range.hi) ∧
            (f₁.kind = .bottom → f₁.range.lo = f₂.range.lo ∧ f₁.range.hi ≤ f₂.range.hi))
            (scanFractalsFrom (i + 1) ((y :: z :: rest') ++ [a]))
            (scanFractalsFrom (i + 1) ((y :: z :: rest') ++ [a'])) :=
          hrec.imp fun f₁ f₂ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
            fun hlt => h.2.2.2.2.1 (by simp only [List.length_cons] at hlt ⊢; omega),
            h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
        simp only [List.cons_append, scanFractalsFrom]
        split
        · exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨le_rfl, rfl⟩,
            fun _ => ⟨rfl, le_rfl⟩⟩ hrec'
        · exact List.Forall₂.cons ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => ⟨le_rfl, rfl⟩,
            fun _ => ⟨rfl, le_rfl⟩⟩ hrec'
        · exact hrec'

private theorem fm32RawAllAdjValid_prefix (policy : InitIncludePolicy) (r : PenRule)
    (xs ys : History (Bar P)) (hvalid : fm32RawAllAdjValid policy r (xs ++ ys)) :
    fm32RawAllAdjValid policy r xs := by
  by_cases hxs : xs = []
  · subst hxs; simp [fm32RawAllAdjValid, klineNormalize, scanLocalFractals, scanFractalsFrom]
  obtain ⟨a, a', rest, hL1_eq, hL2_eq, _, _, hrel⟩ :=
    klineNormalize_append_last_decomp policy xs ys hxs
  set pref := (klineNormalize policy xs).dropLast
  set L1 := klineNormalize policy xs
  set L2 := klineNormalize policy (xs ++ ys)
  have hL2_split : L2 = (pref ++ [a']) ++ rest := by
    rw [hL2_eq, List.append_assoc]; rfl
  obtain ⟨fTail, hfTail_eq, _⟩ := scanLocalFractals_append_tail_ge (pref ++ [a']) rest
  have hch_all : (scanLocalFractals L2).IsChain (ValidPenPair r L2) := hvalid
  rw [hL2_split, hfTail_eq] at hch_all
  have hch_s2' := isChain_append_left hch_all
  have hch_s2 : (scanLocalFractals (pref ++ [a'])).IsChain (ValidPenPair r (pref ++ [a'])) := by
    rw [List.isChain_iff_getElem] at hch_s2' ⊢
    intro i hi
    have h1 := hch_s2' i hi
    have hm1 : (scanLocalFractals (pref ++ [a']))[i]'(by omega) ∈ scanLocalFractals (pref ++ [a']) :=
      List.getElem_mem _
    have hm2 : (scanLocalFractals (pref ++ [a']))[i + 1]'hi ∈ scanLocalFractals (pref ++ [a']) :=
      List.getElem_mem _
    exact (validPenPair_append_iff r (pref ++ [a']) rest hm1 hm2).mp h1
  have hfa : List.Forall₂ (fun f₁ f₂ =>
      f₁.first = f₂.first ∧ f₁.left = f₂.left ∧ f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind ∧
      (f₁.first + 2 < 0 + pref.length → f₁ = f₂) ∧
      (f₁.kind = .top → f₂.range.lo ≤ f₁.range.lo ∧ f₁.range.hi = f₂.range.hi) ∧
      (f₁.kind = .bottom → f₁.range.lo = f₂.range.lo ∧ f₁.range.hi ≤ f₂.range.hi))
      (scanLocalFractals (pref ++ [a])) (scanLocalFractals (pref ++ [a'])) :=
    scanFractalsFrom_append_last_rel 0 pref a a' hrel
  have hlen_eq : (scanLocalFractals (pref ++ [a])).length = (scanLocalFractals (pref ++ [a'])).length :=
    hfa.length_eq
  change (scanLocalFractals L1).IsChain (ValidPenPair r L1)
  rw [hL1_eq, List.isChain_iff_getElem]
  intro i hi
  have hi2 : i + 1 < (scanLocalFractals (pref ++ [a'])).length := by omega
  have hvp2 := List.isChain_iff_getElem.mp hch_s2 i hi2
  set u₁ := (scanLocalFractals (pref ++ [a]))[i]'(by omega)
  set v₁ := (scanLocalFractals (pref ++ [a]))[i + 1]'hi
  set u₂ := (scanLocalFractals (pref ++ [a']))[i]'(by omega)
  set v₂ := (scanLocalFractals (pref ++ [a']))[i + 1]'hi2
  have hget_forall₂ : ∀ {R : LocalFractal P → LocalFractal P → Prop} {l1 l2 : List (LocalFractal P)},
      List.Forall₂ R l1 l2 → ∀ k (hk1 : k < l1.length) (hk2 : k < l2.length), R l1[k] l2[k] := by
    intro R l1 l2 h
    induction h with
    | nil => intro k hk1; simp at hk1
    | cons hab _ ih =>
      intro k hk1 hk2
      cases k with
      | zero => exact hab
      | succ k' => exact ih k' (by simpa using hk1) (by simpa using hk2)
  have hu_rel :
      u₁.first = u₂.first ∧ u₁.left = u₂.left ∧ u₁.middle = u₂.middle ∧ u₁.kind = u₂.kind ∧
      (u₁.first + 2 < 0 + pref.length → u₁ = u₂) ∧
      (u₁.kind = .top → u₂.range.lo ≤ u₁.range.lo ∧ u₁.range.hi = u₂.range.hi) ∧
      (u₁.kind = .bottom → u₁.range.lo = u₂.range.lo ∧ u₁.range.hi ≤ u₂.range.hi) :=
    hget_forall₂ hfa i (by omega) (by omega)
  have hv_rel :
      v₁.first = v₂.first ∧ v₁.left = v₂.left ∧ v₁.middle = v₂.middle ∧ v₁.kind = v₂.kind ∧
      (v₁.first + 2 < 0 + pref.length → v₁ = v₂) ∧
      (v₁.kind = .top → v₂.range.lo ≤ v₁.range.lo ∧ v₁.range.hi = v₂.range.hi) ∧
      (v₁.kind = .bottom → v₁.range.lo = v₂.range.lo ∧ v₁.range.hi ≤ v₂.range.hi) :=
    hget_forall₂ hfa (i + 1) hi hi2
  -- u₁ is strictly before v₁, so u₁.first + 2 < pref.length, hence u₁ = u₂!
  have hv1_mem : v₁ ∈ scanLocalFractals (pref ++ [a]) := List.getElem_mem _
  have hv1_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hv1_mem).2.2
  have hv1_lt : v₁.first + 2 < pref.length + 1 := by
    by_contra h
    have hnone := List.getElem?_eq_none (l := pref ++ [a]) (i := v₁.first + 2) (by simp; omega)
    rw [hnone] at hv1_get; cases hv1_get
  have hu_eq : u₁ = u₂ := by
    apply hu_rel.2.2.2.2.1
    have hlt := hvp2.2.1
    have h1 := hu_rel.1
    have h2 := hv_rel.1
    omega
  -- v₁ and v₂ share first, left, middle, kind (hence center, extreme, extremeAt)
  have hv_center : v₁.center = v₂.center := by simp [LocalFractal.center, hv_rel.1]
  have hv_ext : v₁.extreme = v₂.extreme := by simp [LocalFractal.extreme, hv_rel.2.2.1, hv_rel.2.2.2.1]
  have hv_extAt : v₁.extremeAt = v₂.extremeAt := by simp [LocalFractal.extremeAt, hv_rel.2.2.1, hv_rel.2.2.2.1]
  -- slice [u₁.center .. v₁.center] lies inside pref (since v₁.center = v₁.first + 1 < pref.length)
  have hslice_eq : ((pref ++ [a]).drop u₁.center).take (v₁.center - u₁.center + 1) =
      ((pref ++ [a']).drop u₂.center).take (v₂.center - u₂.center + 1) := by
    have hle : u₁.center + (v₁.center - u₁.center + 1) ≤ pref.length := by
      simp only [LocalFractal.center]; have := hvp2.2.1; have := hu_rel.1; have := hv_rel.1; omega
    rw [hu_eq, hv_center,
      List.drop_append_of_le_length (by simp only [LocalFractal.center] at hle ⊢; omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega),
      List.drop_append_of_le_length (by simp only [LocalFractal.center] at hle ⊢; omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  refine ⟨by rw [hu_eq, hv_rel.2.2.2.1]; exact hvp2.1,
    by rw [hu_eq, hv_rel.1]; exact hvp2.2.1,
    by rw [hu_eq, hv_center]; exact hvp2.2.2.1,
    by rw [hu_eq, hv_extAt]; exact hvp2.2.2.2.1,
    by rw [hu_eq, hv_rel.2.2.1]; exact hvp2.2.2.2.2.1,
    ?_,
    by rw [hslice_eq, hu_eq, hv_ext]; exact hvp2.2.2.2.2.2.2⟩
  intro hdisj
  have hfr2 := hvp2.2.2.2.2.2.1 hdisj
  rw [hu_eq]
  cases huk : u₂.kind with
  | bottom =>
    have hvk2 : v₂.kind = .top := by
      cases h : v₂.kind
      · rfl
      · exact absurd (huk.trans h.symm) hvp2.1
    have hvk1 : v₁.kind = .top := hv_rel.2.2.2.1.trans hvk2
    simp only [huk, ↓reduceIte, Bar.strictUp] at hfr2 ⊢
    have hmono := hv_rel.2.2.2.2.2.1 hvk1
    exact ⟨lt_of_lt_of_le hfr2.1 hmono.1, by rw [hmono.2]; exact hfr2.2⟩
  | top =>
    have hvk2 : v₂.kind = .bottom := by
      cases h : v₂.kind
      · exact absurd (huk.trans h.symm) hvp2.1
      · rfl
    have hvk1 : v₁.kind = .bottom := hv_rel.2.2.2.1.trans hvk2
    simp only [huk, reduceCtorEq, ↓reduceIte, Bar.strictUp] at hfr2 ⊢
    have hmono := hv_rel.2.2.2.2.2.2 hvk1
    exact ⟨by rw [hmono.1]; exact hfr2.1, lt_of_le_of_lt hmono.2 hfr2.2⟩

private theorem scanLocalFractals_dropLast_prefix_of_snoc (pref : List (MergedBar P))
    (a : MergedBar P) :
    (scanLocalFractals (pref ++ [a])).dropLast <+: scanLocalFractals pref := by
  obtain ⟨tail, htail_eq, htail_ge⟩ := scanLocalFractals_append_tail_ge pref [a]
  have htail_len : tail.length ≤ 1 := by
    by_contra hgt
    have hpw := Chan.Proofs.PenInvariantsBase.scanLocalFractals_pairwise_first (pref ++ [a])
    rw [htail_eq] at hpw
    have hpw_t : tail.Pairwise (fun x y => x.first < y.first) :=
      (List.pairwise_append.mp hpw).2.1
    rcases ht : tail with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp [ht] at hgt
    · simp [ht] at hgt
    · rw [ht] at hpw_t
      have hxy : x.first < y.first := (List.pairwise_cons.mp hpw_t).1 y (by simp)
      have hx_ge : pref.length ≤ x.first + 2 := htail_ge x (by simp [ht])
      have hy_mem : y ∈ scanLocalFractals (pref ++ [a]) := by rw [htail_eq, ht]; simp
      have hy_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hy_mem).2.2
      have hy_lt : y.first + 2 < pref.length + 1 := by
        by_contra h
        rw [List.getElem?_eq_none (by simp; omega)] at hy_get
        cases hy_get
      omega
  rw [htail_eq]
  cases ht : tail with
  | nil =>
    simp only [List.append_nil]
    exact List.dropLast_prefix _
  | cons x rest =>
    have hrest : rest = [] := by
      rw [ht] at htail_len
      cases rest with
      | nil => rfl
      | cons _ _ => simp at htail_len
    subst hrest
    simp only [List.dropLast_concat]
    exact List.prefix_refl _

private theorem raw_settled_parsePens_decomp_at (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    ∃ pTail,
      parsePens r (klineNormalize policy h).dropLast tie =
        parsePens r (klineNormalize policy (h.take (i + 1 + 1))).dropLast tie ++ pTail ∧
      ∀ q ∈ pTail, i < q.stop.pivot.right.source.last := by
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by simp [xs]; omega
  have hxs_ne : xs ≠ [] := by intro hnil; rw [hnil] at hxs_len; simp at hxs_len
  obtain ⟨a, a', rest, hL1_eq, hL2_eq, ha'_ge, hrest_ge, _⟩ :=
    klineNormalize_append_last_decomp policy xs ys hxs_ne
  set L1 := (klineNormalize policy xs).dropLast
  set L2 := (klineNormalize policy h).dropLast
  obtain ⟨mTail, hmTail_eq⟩ := klineNormalize_dropLast_prefix_dropLast policy xs ys
  rw [hxy] at hmTail_eq
  have hmTail_gt : ∀ m ∈ mTail, i < m.source.last := by
    intro m hm
    have hL2_full : klineNormalize policy h = L1 ++ (a' :: rest) := by rw [← hxy, hL2_eq]
    have hm_in_drop : m ∈ (L1 ++ mTail).drop L1.length := by
      rw [List.drop_left]; exact hm
    have hpref_full : L2 <+: klineNormalize policy h := List.dropLast_prefix (klineNormalize policy h)
    obtain ⟨t, ht⟩ := hpref_full
    have hle : L1.length ≤ L2.length := by
      have : L1.length + mTail.length = L2.length := by
        have := congrArg List.length hmTail_eq
        simpa [L1, L2] using this
      omega
    have hsub : L2.drop L1.length <+: (klineNormalize policy h).drop L1.length := by
      refine ⟨t, ?_⟩
      rw [← ht, List.drop_append_of_le_length hle]
    have hm_in_L2 : m ∈ L2.drop L1.length := by
      change L1 ++ mTail = L2 at hmTail_eq
      rw [← hmTail_eq]; exact hm_in_drop
    have hm_in_full : m ∈ (klineNormalize policy h).drop L1.length := hsub.subset hm_in_L2
    rw [hL2_full, List.drop_left] at hm_in_full
    rcases List.mem_cons.mp hm_in_full with rfl | hm'
    · omega
    · have := hrest_ge m hm'; omega
  have hmTail_eq' : L1 ++ mTail = L2 := hmTail_eq
  have hvalid2 : fm32AllAdjValid r (L1 ++ mTail) := by
    rw [hmTail_eq']
    refine ⟨?_, hvalid⟩
    obtain ⟨t, ht⟩ := List.dropLast_prefix (klineNormalize policy h)
    have hinc : IsInclusionFree (L2 ++ t) := by
      change IsInclusionFree ((klineNormalize policy h).dropLast ++ t)
      rw [ht]
      exact Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy h
    exact isChain_append_left hinc
  obtain ⟨pTail, hpeq, hpge⟩ := merged_allAdj_parsePens_decomp r tie L1 mTail hvalid2
  refine ⟨pTail, by rw [hmTail_eq'] at hpeq; exact hpeq, ?_⟩
  intro q hq
  have hq_ge := hpge q hq
  have hq_stop_mem : q.stop.pivot ∈ scanLocalFractals L2 := by
    have hq_in : q ∈ parsePens r L2 tie := by
      rw [← hmTail_eq', hpeq]; exact List.mem_append_right _ hq
    have hmap := parsePens_map_stop r L2 tie
    have hstop_in : q.stop.pivot ∈ (penPivots r L2 tie).tail := by
      rw [← hmap]; exact List.mem_map_of_mem hq_in
    have hsub := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r L2 tie).1
    exact hsub.subset (List.mem_of_mem_tail hstop_in)
  have hr_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? L2 hq_stop_mem).2.2
  rw [← hmTail_eq', List.getElem?_append_right hq_ge] at hr_get
  exact hmTail_gt q.stop.pivot.right (List.mem_of_getElem? hr_get)

public section

/-! ## 第 2 项（正向）：全相邻成笔子类上的前缀稳定性 -/

/-- 若合并 K 线延拓整列满足 `fm32AllAdjValid r (xs ++ ys)`，则原历史的保留端点列与笔表
分别是延拓后保留端点列与笔表的前缀。 -/
theorem fm32_merged_allAdj_append_prefix (r : PenRule) (tie : PenTiePolicy)
    (xs ys : History (MergedBar P))
    (hvalid : fm32AllAdjValid r (xs ++ ys)) :
    penPivots r xs tie <+: penPivots r (xs ++ ys) tie ∧
    parsePens r xs tie <+: parsePens r (xs ++ ys) tie := by
  have hvalid_xs := fm32AllAdjValid_prefix r xs ys hvalid
  have hp_all : penPivots r (xs ++ ys) tie = scanLocalFractals (xs ++ ys) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r (xs ++ ys)
      hvalid.1 hvalid.2).2.2.2 tie
  have hp_xs : penPivots r xs tie = scanLocalFractals xs :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r xs
      hvalid_xs.1 hvalid_xs.2).2.2.2 tie
  constructor
  · rw [hp_xs, hp_all]
    exact Chan.Proofs.FractalBasics.fm31_merged_scan_append_prefix xs ys
  · obtain ⟨pTail, hpeq, _⟩ := merged_allAdj_parsePens_decomp r tie xs ys hvalid
    exact ⟨pTail, hpeq.symm⟩

/-- 若原始 K 线延拓整列归并后满足 `fm32RawAllAdjValid policy r (xs ++ ys)`，
则原历史归并解析后去掉末一笔所得的笔表是延拓后笔表的前缀。 -/
theorem fm32_raw_allAdj_dropLast_append_prefix (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (xs ys : History (Bar P))
    (hvalid : fm32RawAllAdjValid policy r (xs ++ ys)) :
    (parsePens r (klineNormalize policy xs) tie).dropLast <+:
      parsePens r (klineNormalize policy (xs ++ ys)) tie := by
  by_cases hxs : xs = []
  · subst hxs
    have hnil : parsePens r (klineNormalize policy ([] : List (Bar P))) tie = [] :=
      fm32_parsePens_eq_nil_of_merged_len_le_five r tie _ (by simp [klineNormalize])
    rw [hnil]
    exact List.nil_prefix
  have hvalid_xs := fm32RawAllAdjValid_prefix policy r xs ys hvalid
  set L1 := klineNormalize policy xs
  set L2 := klineNormalize policy (xs ++ ys)
  have hfree1 := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy xs
  have hfree2 := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy (xs ++ ys)
  have hp1 : penPivots r L1 tie = scanLocalFractals L1 :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r L1 hfree1 hvalid_xs).2.2.2 tie
  have hp2 : penPivots r L2 tie = scanLocalFractals L2 :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r L2 hfree2 hvalid).2.2.2 tie
  obtain ⟨a, a', rest, hL1_eq, hL2_eq, _, _, _⟩ :=
    klineNormalize_append_last_decomp policy xs ys hxs
  have hL1_eq' : L1 = L1.dropLast ++ [a] := hL1_eq
  have hL2_eq' : L2 = L1.dropLast ++ (a' :: rest) := hL2_eq
  have hs_pref1 : (scanLocalFractals L1).dropLast <+: scanLocalFractals L1.dropLast := by
    conv => lhs; rw [hL1_eq']
    exact scanLocalFractals_dropLast_prefix_of_snoc L1.dropLast a
  have hs_pref2 : scanLocalFractals L1.dropLast <+: scanLocalFractals L2 := by
    rw [hL2_eq']; exact Chan.Proofs.FractalBasics.fm31_merged_scan_append_prefix L1.dropLast (a' :: rest)
  obtain ⟨sTail, hsTail_eq⟩ := hs_pref1.trans hs_pref2
  change (parsePens r L1 tie).dropLast <+: parsePens r L2 tie
  unfold parsePens
  rw [hp1, hp2]
  cases hs1 : scanLocalFractals L1 with
  | nil => simp
  | cons f fs =>
    cases fs with
    | nil => simp [connectPivots]
    | cons g gs =>
      have hch1 : (scanLocalFractals L1).IsChain (ValidPenPair r L1) := hvalid_xs
      rw [hs1] at hch1
      have hdl_eq := connectPivots_dropLast_of_isChain r L1 ⟨f, none, by simp⟩ (g :: gs) hch1
      rw [hdl_eq]
      have hdl_cons : (f :: g :: gs).dropLast = f :: (g :: gs).dropLast := rfl
      rw [hs1, hdl_cons, List.cons_append] at hsTail_eq
      rw [← hsTail_eq]
      have hch2 : (scanLocalFractals L2).IsChain (ValidPenPair r L2) := hvalid
      rw [← hsTail_eq] at hch2
      obtain ⟨pTail, hpeq, _, _⟩ := connectPivots_append_of_isChain r L2
        ⟨f, none, by simp⟩ (g :: gs).dropLast sTail hch2
      exact ⟨pTail, hpeq.symm⟩

/-- 若原始 K 线延拓整列归并并去掉末项后满足 `fm32RawSettledAllAdjValid policy r (xs ++ ys)`，
则原历史归并去末项后解析出的笔表是延拓后对应笔表的前缀。 -/
theorem fm32_raw_settled_allAdj_append_prefix (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (xs ys : History (Bar P))
    (hvalid : fm32RawSettledAllAdjValid policy r (xs ++ ys)) :
    parsePens r (klineNormalize policy xs).dropLast tie <+:
      parsePens r (klineNormalize policy (xs ++ ys)).dropLast tie := by
  obtain ⟨mTail, hmTail_eq⟩ := klineNormalize_dropLast_prefix_dropLast policy xs ys
  have hfree2 : IsInclusionFree (klineNormalize policy (xs ++ ys)).dropLast := by
    have hfull := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy (xs ++ ys)
    obtain ⟨t, ht⟩ := List.dropLast_prefix (klineNormalize policy (xs ++ ys))
    rw [← ht] at hfull
    exact isChain_append_left hfull
  have hvalid' : fm32AllAdjValid r ((klineNormalize policy xs).dropLast ++ mTail) := by
    rw [hmTail_eq]; exact ⟨hfree2, hvalid⟩
  have hres := (fm32_merged_allAdj_append_prefix r tie (klineNormalize policy xs).dropLast mTail hvalid').2
  rwa [hmTail_eq] at hres

/-! ## 第 7 项（第二组）：全相邻成笔子类上的有限确认延迟（延迟 1） -/

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
按终点中心下标 `i` 读取完整 `Pen` 的 `fm32MergedPenEndingAt` 在截到 `i + 1` 的前缀与全列上读数相同。 -/
theorem fm32_merged_allAdj_penEndingAt_causal_one (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm32MergedPenEndingAt r tie (h.take (i + 1 + 1)) i = fm32MergedPenEndingAt r tie h i := by
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by simp [xs]; omega
  obtain ⟨pTail, hpeq, hpge⟩ := merged_allAdj_parsePens_decomp r tie xs ys (by rwa [hxy])
  have htail_none : pTail.find? (fun q => q.stop.pivot.center == i) = none := by
    rw [List.find?_eq_none]
    intro q hq
    have hge := hpge q hq
    simp only [LocalFractal.center, beq_iff_eq]
    omega
  unfold fm32MergedPenEndingAt
  rw [← hxy, hpeq, List.find?_append, htail_none, Option.or_none]

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
终点中心不大于 `i` 的笔数 `fm32MergedPenCountUpTo` 在截到 `i + 1` 的前缀与全列上读数相同。 -/
theorem fm32_merged_allAdj_penCountUpTo_causal_one (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm32MergedPenCountUpTo r tie (h.take (i + 1 + 1)) i = fm32MergedPenCountUpTo r tie h i := by
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by simp [xs]; omega
  obtain ⟨pTail, hpeq, hpge⟩ := merged_allAdj_parsePens_decomp r tie xs ys (by rwa [hxy])
  have htail_nil : pTail.filter (fun q => decide (q.stop.pivot.center ≤ i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro q hq hle
    have hge := hpge q hq
    have hle' : q.stop.pivot.center ≤ i := of_decide_eq_true hle
    simp only [LocalFractal.center] at hle'
    omega
  unfold fm32MergedPenCountUpTo
  rw [← hxy, hpeq, List.filter_append, htail_nil, List.append_nil]

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，只要存在下标 `i + 1`，
下标 `i` 是否为笔端点的 `fm32MergedHasPivotAt` 在截到 `i + 1` 的前缀与全列上读数相同。 -/
theorem fm32_merged_allAdj_hasPivotAt_causal_one (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (i : Nat)
    (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) :
    fm32MergedHasPivotAt r tie (h.take (i + 1 + 1)) i = fm32MergedHasPivotAt r tie h i := by
  have hvalid_pre : fm32AllAdjValid r (h.take (i + 1 + 1)) := by
    apply fm32AllAdjValid_prefix r (h.take (i + 1 + 1)) (h.drop (i + 1 + 1))
    rwa [List.take_append_drop]
  have hp_all : penPivots r h tie = scanLocalFractals h :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r h
      hvalid.1 hvalid.2).2.2.2 tie
  have hp_pre : penPivots r (h.take (i + 1 + 1)) tie = scanLocalFractals (h.take (i + 1 + 1)) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r (h.take (i + 1 + 1))
      hvalid_pre.1 hvalid_pre.2).2.2.2 tie
  have hc := Chan.Proofs.FractalBasics.fm31_merged_hasCenter_causal_one (P := P) h i hi
  unfold fm32MergedHasPivotAt
  rw [hp_pre, hp_all]
  simpa [Chan.Proofs.FractalBasics.fm31MergedHasCenterAt,
    Chan.Proofs.FractalBasics.fm31MergedCenterAt, List.isSome_find?] using hc

/-- 在满足 `fm32RawSettledAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
先归并去末项再解析并按终点右翼原始末端 `i` 读取完整 `Pen` 的 `fm32RawSettledPenAtRightEnd` 在截到 `i + 1` 的前缀与全历史上相同。 -/
theorem fm32_raw_allAdj_settledPenAtRightEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm32RawSettledPenAtRightEnd policy r tie (h.take (i + 1 + 1)) i =
      fm32RawSettledPenAtRightEnd policy r tie h i := by
  obtain ⟨pTail, hpeq, hpgt⟩ := raw_settled_parsePens_decomp_at policy r tie h i hvalid hi
  have htail_none : pTail.find? (fun q => q.stop.pivot.right.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro q hq
    have hgt := hpgt q hq
    simp only [beq_iff_eq]
    omega
  unfold fm32RawSettledPenAtRightEnd
  rw [hpeq, List.find?_append, htail_none, Option.or_none]

/-- 在满足 `fm32RawAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
完整归并后统计终点中心原始末端不大于 `i` 的笔数 `fm32RawPenCountUpToEnd` 在截到 `i + 1` 的前缀与全历史上相同。 -/
theorem fm32_raw_allAdj_penCountUpToEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm32RawPenCountUpToEnd policy r tie (h.take (i + 1 + 1)) i =
      fm32RawPenCountUpToEnd policy r tie h i := by
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by simp [xs]; omega
  have hxs_ne : xs ≠ [] := by intro hnil; rw [hnil] at hxs_len; simp at hxs_len
  have hvalid_xs : fm32RawAllAdjValid policy r xs :=
    fm32RawAllAdjValid_prefix policy r xs ys (by rwa [hxy])
  have hfree_xs := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy xs
  have hfree_h := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy h
  have hp_xs : penPivots r (klineNormalize policy xs) tie = scanLocalFractals (klineNormalize policy xs) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _ hfree_xs hvalid_xs).2.2.2 tie
  have hp_h : penPivots r (klineNormalize policy h) tie = scanLocalFractals (klineNormalize policy h) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _ hfree_h hvalid).2.2.2 tie
  obtain ⟨a, a', rest, hL1_eq, hL2_eq, ha'_ge, hrest_ge, hrel⟩ :=
    klineNormalize_append_last_decomp policy xs ys hxs_ne
  set pref := (klineNormalize policy xs).dropLast
  have hL2_h : klineNormalize policy h = (pref ++ [a']) ++ rest := by
    rw [← hxy, hL2_eq, List.append_assoc]; rfl
  obtain ⟨fTail, hfTail_eq, hfTail_ge⟩ := scanLocalFractals_append_tail_ge (pref ++ [a']) rest
  have hfa : List.Forall₂ (fun f₁ f₂ =>
      f₁.first = f₂.first ∧ f₁.left = f₂.left ∧ f₁.middle = f₂.middle ∧ f₁.kind = f₂.kind ∧
      (f₁.first + 2 < 0 + pref.length → f₁ = f₂) ∧
      (f₁.kind = .top → f₂.range.lo ≤ f₁.range.lo ∧ f₁.range.hi = f₂.range.hi) ∧
      (f₁.kind = .bottom → f₁.range.lo = f₂.range.lo ∧ f₁.range.hi ≤ f₂.range.hi))
      (scanLocalFractals (pref ++ [a])) (scanLocalFractals (pref ++ [a'])) :=
    scanFractalsFrom_append_last_rel 0 pref a a' hrel
  have hfTail_gt : ∀ f ∈ fTail, i < f.middle.source.last := by
    intro f hf
    have hf_mem : f ∈ scanLocalFractals (klineNormalize policy h) := by
      rw [hL2_h, hfTail_eq]; exact List.mem_append_right _ hf
    have hmid_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hf_mem).2.1
    have hge_idx : (pref ++ [a']).length ≤ f.first + 2 := hfTail_ge f hf
    have hcenter_ge : pref.length ≤ f.center := by
      simp only [List.length_append, List.length_singleton, LocalFractal.center] at hge_idx ⊢; omega
    have hL2_h' : klineNormalize policy h = pref ++ (a' :: rest) := by rw [← hxy, hL2_eq]
    rw [hL2_h', List.getElem?_append_right hcenter_ge] at hmid_get
    rcases List.mem_cons.mp (List.mem_of_getElem? hmid_get) with rfl | hmrest
    · omega
    · have := hrest_ge f.middle hmrest; omega
  have hlen_filter_eq : ∀ (s1 s2 : List (LocalFractal P)),
      List.Forall₂ (fun f₁ f₂ => f₁.middle = f₂.middle) s1 s2 →
      (s1.filter fun f => decide (f.middle.source.last ≤ i)).length =
      (s2.filter fun f => decide (f.middle.source.last ≤ i)).length := by
    intro s1 s2 h
    induction h with
    | nil => rfl
    | cons heq _ ih =>
      simp only [List.filter_cons, heq]
      cases decide (_ ≤ i) <;> simp [ih]
  have hmap_xs : ((parsePens r (klineNormalize policy xs) tie).filter
      fun q => decide (q.stop.pivot.middle.source.last ≤ i)).length =
      ((scanLocalFractals (klineNormalize policy xs)).tail.filter
        fun f => decide (f.middle.source.last ≤ i)).length := by
    rw [← hp_xs, ← parsePens_map_stop r (klineNormalize policy xs) tie, List.filter_map,
      List.length_map]
    rfl
  have hmap_h : ((parsePens r (klineNormalize policy h) tie).filter
      fun q => decide (q.stop.pivot.middle.source.last ≤ i)).length =
      ((scanLocalFractals (klineNormalize policy h)).tail.filter
        fun f => decide (f.middle.source.last ≤ i)).length := by
    rw [← hp_h, ← parsePens_map_stop r (klineNormalize policy h) tie, List.filter_map,
      List.length_map]
    rfl
  unfold fm32RawPenCountUpToEnd
  rw [hmap_xs, hmap_h, hL1_eq, hL2_h, hfTail_eq]
  have hfa_mid : List.Forall₂ (fun f₁ f₂ => f₁.middle = f₂.middle)
      (scanLocalFractals (pref ++ [a])) (scanLocalFractals (pref ++ [a'])) :=
    hfa.imp fun _ _ h => h.2.2.1
  have hfTail_nil : (fTail.filter fun f => decide (f.middle.source.last ≤ i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro f hf hle
    have hgt := hfTail_gt f hf
    have hle' := of_decide_eq_true hle
    omega
  generalize scanLocalFractals (pref ++ [a]) = s1 at hfa_mid ⊢
  generalize scanLocalFractals (pref ++ [a']) = s2 at hfa_mid ⊢
  cases hfa_mid with
  | nil =>
    simp only [List.tail_nil, List.nil_append, List.filter_nil, List.length_nil]
    have hft_tail_nil : (fTail.tail.filter fun f => decide (f.middle.source.last ≤ i)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro f hf hle
      have hgt := hfTail_gt f (List.mem_of_mem_tail hf)
      have hle' := of_decide_eq_true hle
      omega
    simp [hft_tail_nil]
  | cons _ htail_rel =>
    simp only [List.cons_append, List.tail_cons, List.filter_append, hfTail_nil, List.append_nil]
    exact hlen_filter_eq _ _ htail_rel

/-- 在满足 `fm32RawAllAdjValid policy r h` 的原始 K 线历史上，只要存在原始下标 `i + 1`，
完整归并后按中心原始末端 `i` 读取是否为笔端点的 `fm32RawHasPivotAtEnd` 在截到 `i + 1` 的前缀与全历史上相同。 -/
theorem fm32_raw_allAdj_hasPivotAtEnd_causal_one (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat)
    (hvalid : fm32RawAllAdjValid policy r h) (hi : i + 1 < h.length) :
    fm32RawHasPivotAtEnd policy r tie (h.take (i + 1 + 1)) i =
      fm32RawHasPivotAtEnd policy r tie h i := by
  have hvalid_pre : fm32RawAllAdjValid policy r (h.take (i + 1 + 1)) := by
    apply fm32RawAllAdjValid_prefix policy r (h.take (i + 1 + 1)) (h.drop (i + 1 + 1))
    rwa [List.take_append_drop]
  have hfree_pre := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy (h.take (i + 1 + 1))
  have hfree_h := Chan.Proofs.KlineBasics.klineNormalize_inclusionFree policy h
  have hp_pre : penPivots r (klineNormalize policy (h.take (i + 1 + 1))) tie =
      scanLocalFractals (klineNormalize policy (h.take (i + 1 + 1))) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _ hfree_pre hvalid_pre).2.2.2 tie
  have hp_h : penPivots r (klineNormalize policy h) tie = scanLocalFractals (klineNormalize policy h) :=
    (Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule r _ hfree_h hvalid).2.2.2 tie
  have hc := Chan.Proofs.FractalBasics.fm31_raw_settled_hasCenter_causal_one (P := P) policy h i hi
  unfold fm32RawHasPivotAtEnd
  rw [hp_pre, hp_h]
  simpa [Chan.Proofs.FractalBasics.fm31RawSettledHasCenterAtEnd,
    Chan.Proofs.FractalBasics.fm31RawSettledCenterAtEnd, List.isSome_find?] using hc

/-- 在满足 `fm32AllAdjValid r h` 的合并 K 线历史上，若第 `j` 笔为 `some q`，
则终点中心后一根在历史内，截到终点中心时尚未产出第 `j` 笔，再多一根后即固定为 `some q`。 -/
theorem fm32_merged_allAdj_penAt_end_window (r : PenRule) (tie : PenTiePolicy)
    (h : History (MergedBar P)) (j : Nat) (q : Pen P)
    (hvalid : fm32AllAdjValid r h)
    (hq : fm32MergedPenAt r tie h j = some q) :
    q.stop.pivot.center + 1 < h.length ∧
      fm32MergedPenAt r tie (h.take (q.stop.pivot.center + 1)) j = none ∧
      fm32MergedPenAt r tie (h.take (q.stop.pivot.center + 2)) j = some q := by
  have hq_mem : q ∈ parsePens r h tie := List.mem_of_getElem? hq
  have hstop_mem : q.stop.pivot ∈ scanLocalFractals h := by
    have hmap := parsePens_map_stop r h tie
    have hst : q.stop.pivot ∈ (penPivots r h tie).tail := by
      rw [← hmap]; exact List.mem_map_of_mem hq_mem
    have hsub := (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r h tie).1
    exact hsub.subset (List.mem_of_mem_tail hst)
  have hr_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? h hstop_mem).2.2
  have hlt : q.stop.pivot.center + 1 < h.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (l := h) (i := q.stop.pivot.first + 2)
      (by simp only [LocalFractal.center] at hge; omega)
    rw [hnone] at hr_get; cases hr_get
  refine ⟨hlt, ?_, ?_⟩
  · set h1 := h.take (q.stop.pivot.center + 1)
    have hpref := (fm32_merged_allAdj_append_prefix r tie h1 (h.drop (q.stop.pivot.center + 1))
      (by rwa [List.take_append_drop])).2
    rw [List.take_append_drop] at hpref
    obtain ⟨t, ht⟩ := hpref
    by_cases hj : j < (parsePens r h1 tie).length
    · exfalso
      have hget1 : (parsePens r h1 tie)[j]? = some q := by
        have hq' : (parsePens r h tie)[j]? = some q := hq
        rw [← ht, List.getElem?_append_left hj] at hq'
        exact hq'
      have hq1_mem : q ∈ parsePens r h1 tie := List.mem_of_getElem? hget1
      have hstop1 : q.stop.pivot ∈ scanLocalFractals h1 := by
        have hmap := parsePens_map_stop r h1 tie
        have hst : q.stop.pivot ∈ (penPivots r h1 tie).tail := by
          rw [← hmap]; exact List.mem_map_of_mem hq1_mem
        exact (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r h1 tie).1.subset (List.mem_of_mem_tail hst)
      have hr1 := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? h1 hstop1).2.2
      have h1_len : h1.length ≤ q.stop.pivot.center + 1 := List.length_take_le _ _
      have hnone := List.getElem?_eq_none (l := h1) (i := q.stop.pivot.first + 2)
        (by simp only [LocalFractal.center] at h1_len; omega)
      rw [hnone] at hr1; cases hr1
    · exact List.getElem?_eq_none (Nat.le_of_not_lt hj)
  · set h2 := h.take (q.stop.pivot.center + 2)
    have h2_len : h2.length = q.stop.pivot.center + 2 := by simp [h2]; omega
    obtain ⟨pTail, hpeq, hpge⟩ := merged_allAdj_parsePens_decomp r tie h2
      (h.drop (q.stop.pivot.center + 2)) (by rwa [List.take_append_drop])
    rw [List.take_append_drop] at hpeq
    have hj : j < (parsePens r h2 tie).length := by
      by_contra hge
      have hle := Nat.le_of_not_lt hge
      have hq' : (parsePens r h tie)[j]? = some q := hq
      rw [hpeq, List.getElem?_append_right hle] at hq'
      have hq_tail : q ∈ pTail := List.mem_of_getElem? hq'
      have hbound := hpge q hq_tail
      simp only [LocalFractal.center] at h2_len
      omega
    have hq' : (parsePens r h tie)[j]? = some q := hq
    rw [hpeq, List.getElem?_append_left hj] at hq'
    exact hq'

/-- 在满足 `fm32RawSettledAllAdjValid policy r h` 的原始 K 线历史上，若先归并去末项再解析的第 `j` 笔为 `some q`，
记终点右翼的原始来源末端为 `e`，则 `e + 1 < h.length`，截到 `e` 时第 `j` 笔为 `none`，截到 `e + 1` 时已固定为 `some q`。 -/
theorem fm32_raw_settled_allAdj_penAt_end_window (policy : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (j : Nat) (q : Pen P)
    (hvalid : fm32RawSettledAllAdjValid policy r h)
    (hq : (parsePens r (klineNormalize policy h).dropLast tie)[j]? = some q) :
    q.stop.pivot.right.source.last + 1 < h.length ∧
      (parsePens r (klineNormalize policy (h.take (q.stop.pivot.right.source.last + 1))).dropLast tie)[j]? = none ∧
      (parsePens r (klineNormalize policy (h.take (q.stop.pivot.right.source.last + 2))).dropLast tie)[j]? = some q := by
  set e := q.stop.pivot.right.source.last
  have hlt_of_in_dropLast : ∀ (h' : History (Bar P)) (p : Pen P),
      p ∈ parsePens r (klineNormalize policy h').dropLast tie →
      p.stop.pivot.right.source.last + 1 < h'.length := by
    intro h' p hp
    have hstop : p.stop.pivot ∈ scanLocalFractals (klineNormalize policy h').dropLast := by
      have hmap := parsePens_map_stop r (klineNormalize policy h').dropLast tie
      have hst : p.stop.pivot ∈ (penPivots r (klineNormalize policy h').dropLast tie).tail := by
        rw [← hmap]; exact List.mem_map_of_mem hp
      exact (Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp r _ tie).1.subset (List.mem_of_mem_tail hst)
    have hr_get := (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? _ hstop).2.2
    set ms := klineNormalize policy h'
    have hidx_lt : p.stop.pivot.first + 2 < ms.dropLast.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hr_get; cases hr_get
    have hms_len : p.stop.pivot.first + 2 + 1 < ms.length := by
      simp only [List.length_dropLast] at hidx_lt; omega
    have hlast_idx : ms.length - 1 < ms.length := by omega
    have hgap := source_chain_gap ms (Chan.Proofs.KlineBasics.klineNormalize_source_chain policy h')
      (by omega : p.stop.pivot.first + 2 < ms.length) hlast_idx (by omega)
    have hr_eq : ms[p.stop.pivot.first + 2]'(by omega) = p.stop.pivot.right := by
      rw [List.getElem?_eq_getElem hidx_lt] at hr_get
      have hdl := Option.some.inj hr_get
      have hget_dl : ms.dropLast[p.stop.pivot.first + 2]'hidx_lt = ms[p.stop.pivot.first + 2]'(by omega) :=
        List.getElem_dropLast hidx_lt
      exact hget_dl.symm.trans hdl
    have hlast_lt := klineNormalize_source_last_lt policy h' hlast_idx
    have hord := ms[ms.length - 1].source.ordered
    rw [hr_eq] at hgap
    change ms[ms.length - 1].source.last < h'.length at hlast_lt
    omega
  have hlt : e + 1 < h.length := hlt_of_in_dropLast h q (List.mem_of_getElem? hq)
  refine ⟨hlt, ?_, ?_⟩
  · set h1 := h.take (e + 1)
    have hpref := fm32_raw_settled_allAdj_append_prefix policy r tie h1 (h.drop (e + 1))
      (by rwa [List.take_append_drop])
    rw [List.take_append_drop] at hpref
    obtain ⟨t, ht⟩ := hpref
    by_cases hj : j < (parsePens r (klineNormalize policy h1).dropLast tie).length
    · exfalso
      have hq1 : (parsePens r (klineNormalize policy h1).dropLast tie)[j]? = some q := by
        have hq' := hq
        rw [← ht, List.getElem?_append_left hj] at hq'
        exact hq'
      have hlt1 := hlt_of_in_dropLast h1 q (List.mem_of_getElem? hq1)
      have h1_len : h1.length ≤ e + 1 := List.length_take_le _ _
      omega
    · exact List.getElem?_eq_none (Nat.le_of_not_lt hj)
  · obtain ⟨pTail, hpeq, hpgt⟩ := raw_settled_parsePens_decomp_at policy r tie h e hvalid hlt
    have hj : j < (parsePens r (klineNormalize policy (h.take (e + 1 + 1))).dropLast tie).length := by
      by_contra hge
      have hle := Nat.le_of_not_lt hge
      have hq' := hq
      rw [hpeq, List.getElem?_append_right hle] at hq'
      have hgt := hpgt q (List.mem_of_getElem? hq')
      omega
    have hq' := hq
    rw [hpeq, List.getElem?_append_left hj] at hq'
    simpa [e] using hq'

end

end Chan.Proofs.PenBasics
