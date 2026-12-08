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

end Chan.Proofs.PenBasics
