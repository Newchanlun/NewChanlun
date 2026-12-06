module

public import Chan.Defs.Base.Instance
public import Chan.Proofs.SegLandMain

/-!
# 取笔管线与 `segmentBase` 公开定理（#2517）

本模块将 `Chan.Proofs.PenBridge`（`parsePens` 输出满足相邻共端 `penLinks` 与双向几何 `penGeometry`）
与 `Chan.Proofs.SegLandMain`（主干 `segmentTrace .main`、`parseSegments .main` 四项一般定理与方向交替）
直接拼接，消除笔表共端、双向几何与起点上界前提，在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上给出：

1. `segmentBase` 越界起点返回空（`segmentBase_eq_nil_of_le`，对任意 `SegRuleConfig` 成立）；
2. 直接面向 `parsePens r bars tie` 输出的四项一般定理与 `parseSegments .main` 全记录等式
   （对任意取笔规则 `r`、任意合并 K 线列 `bars`、任意破平策略 `tie`、任意起点 `start` 成立）；
3. 面向 `klineNormalize` 与主干 `segmentBase` 的五条管线定理：
   - 原始切片有效、重建与包络极值（`pipeline_main_rawValid_and_extrema`）；
   - 完整良构与 `segmentBase` 全记录等式（`pipeline_main_wellformed_and_m4_exact`，
     因主干 `segmentBase` 固定使用默认取早破平策略 `PenTiePolicy.preferEarlier`，本定理如实陈述于该默认策略）；
   - 足量燃料确定性（`pipeline_main_deterministic`，保留 `fuel ≥ (pens.drop start).length` 燃料下界）；
   - 笔前缀延拓稳定（`pipeline_main_confirmed_stable_pen_prefix`，针对同一份已解析笔表的任意前缀 `pens.take k`）；
   - K 线追加条件延拓稳定（`pipeline_main_confirmed_stable_kline_of_pen_prefix`，
     显式带「旧笔表仍是新笔表的前缀」这一充分前提，不陈述无条件的 K 线级稳定）；
4. 非主配置（`cfg ≠ .main`）在 `segmentBase` 上的全记录等式（`pipeline_nonmain_m4_exact`）。
-/

@[expose] public section

namespace Chan.Proofs.SegLand

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.PenBridge

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 一、`segmentBase` 越界起点返回空 -/

/-- 主干 `segmentBase` 在显式起点满足 `(parsePens r (klineNormalize policy xs)).length ≤ start` 时返回空输出
（涵盖任意 `SegRuleConfig`，以及相等与严格越界两种情形）。 -/
theorem segmentBase_eq_nil_of_le (policy : InitIncludePolicy) (r : PenRule) (start : Nat)
    (cfg : SegRuleConfig) (xs : List (Bar P))
    (hle : (parsePens r (klineNormalize policy xs)).length ≤ start) :
    (segmentBase policy r start cfg).build xs = ⟨⟨[], .nil⟩⟩ := by
  simp only [segmentBase]
  rw [parseSegments_eq_nil_of_le cfg _ start hle]

/-! ## 二、直接面向 `parsePens r bars tie` 输出的一般定理（任意合并 K 线列、任意规则与破平策略） -/

/-- 对 `parsePens r bars tie` 的输出，主干 `segmentTrace .main` 满足原始切片有效、重建与包络极值定理，
无需额外笔表前提或起点上界。 -/
theorem parsePens_main_rawValid_and_extrema (r : PenRule) (bars : List (MergedBar P))
    (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r bars tie
    RawValidAll pens (modelRunRows pens start) ∧
    (∀ s ∈ segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      segmentOfPens s.firstPen s.endedBy slice = some s ∧
      RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true) ∧
    (∀ s ∈ segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi)) := by
  dsimp only
  have ch := parsePens_isChain_links r bars tie
  have hg := parsePens_penGeometry r bars tie
  exact ⟨modelRowTrace_rawValidAll_any_start _ start ch hg,
         segmentTrace_main_rawValid _ start ch hg,
         segmentTrace_main_toSeg_extrema _ start ch hg⟩

/-- 对 `parsePens r bars tie` 的输出，主干 `segmentTrace .main` 完整良构，且 `parseSegments .main`
的各项逐项等于 `(segmentTrace .main pens start).map Segment.toSeg`（对任意破平策略 `tie` 与任意起点成立）。 -/
theorem parsePens_main_wellformed_and_parseSegments_eq (r : PenRule) (bars : List (MergedBar P))
    (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r bars tie
    let ss := segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) ∧
    (parseSegments .main pens start).items = ss.map Segment.toSeg := by
  dsimp only
  have ch := parsePens_isChain_links r bars tie
  have hg := parsePens_penGeometry r bars tie
  have hwf := segmentTrace_main_wellformed _ start ch hg
  exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2, parseSegments_main_eq_map_toSeg _ start ch hg⟩

/-- 对 `parsePens r bars tie` 的输出，主干 `segmentTrace.walkMain` 在满足 `fuel ≥ (pens.drop start).length`
时与 `segmentTrace .main` 相等（任意起点与破平策略）。 -/
theorem parsePens_main_deterministic (r : PenRule) (bars : List (MergedBar P))
    (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r bars tie
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel =
        segmentTrace .main pens start :=
  segmentTrace_main_deterministic (parsePens r bars tie) start

/-- 对 `parsePens r bars tie` 的输出取任意前缀 `pens.take k`，主干 `segmentTrace .main` 的已确认段列表
保持为整条笔表已确认段列表的前缀（任意 `k`、任意起点与破平策略）。 -/
theorem parsePens_main_confirmed_stable_prefix (r : PenRule) (bars : List (MergedBar P))
    (k : Nat) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r bars tie
    ((segmentTrace .main (pens.take k) start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) :=
  segmentTrace_main_confirmed_stable_take (parsePens r bars tie) k start
    (parsePens_isChain_links r bars tie) (parsePens_penGeometry r bars tie)

/-! ## 三、面向 `klineNormalize` 与 `segmentBase` 的管线定理 -/

/-- **管线定理 1（原始切片有效、重建与包络极值）**：对任意原始 K 线列 `xs`、包含策略 `policy`、
取笔规则 `r`、破平策略 `tie` 与任意起点 `start`，在 `parsePens r (klineNormalize policy xs) tie` 的输出上，
证明模型工作行轨迹满足 `RawValidAll`，主干 `segmentTrace .main` 每段（含未完成尾段）的原笔切片有效且
可由 `segmentOfPens` 重建，`Segment.toSeg` 的包络即为该切片的真实高低极值。 -/
theorem pipeline_main_rawValid_and_extrema (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    RawValidAll pens (modelRunRows pens start) ∧
    (∀ s ∈ segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      segmentOfPens s.firstPen s.endedBy slice = some s ∧
      RawSegValid pens (s.firstPen, s.firstPen + 3 + s.more.length, s.endedBy) ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true) ∧
    (∀ s ∈ segmentTrace .main pens start,
      let slice := rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi)) :=
  parsePens_main_rawValid_and_extrema r (klineNormalize policy xs) start tie

/-- **管线定理 2（完整良构与 `segmentBase` 全记录等式）**：对任意原始 K 线列 `xs`、包含策略 `policy`、
取笔规则 `r` 与任意起点 `start`，在 `parsePens r (klineNormalize policy xs)`（默认取早破平策略
`PenTiePolicy.preferEarlier`，与主干 `segmentBase` 一致）的输出上，主干 `segmentTrace .main` 完整良构，
且主干 `((segmentBase policy r start .main).build xs).seq.items` 逐项等于 `ss.map Segment.toSeg`
（保留起笔方向、实际包络、来源跨度以及真实入口价与出口价）。 -/
theorem pipeline_main_wellformed_and_m4_exact (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) :
    let pens := parsePens r (klineNormalize policy xs)
    let ss := segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) ∧
    ((segmentBase policy r start .main).build xs).seq.items = ss.map Segment.toSeg := by
  simpa [segmentBase] using
    parsePens_main_wellformed_and_parseSegments_eq r (klineNormalize policy xs) start .preferEarlier

/-- **管线定理 3（足量燃料确定性）**：对任意原始 K 线列 `xs`、包含策略 `policy`、取笔规则 `r`、
破平策略 `tie` 与任意起点 `start`，在 `parsePens r (klineNormalize policy xs) tie` 的输出上，
当 `fuel ≥ (pens.drop start).length` 时，`segmentTrace.walkMain` 与 `segmentTrace .main` 输出相等。 -/
theorem pipeline_main_deterministic (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel =
        segmentTrace .main pens start :=
  parsePens_main_deterministic r (klineNormalize policy xs) start tie

/-- **管线定理 4a（笔列前缀延拓稳定）**：对同一份由 `parsePens r (klineNormalize policy xs) tie`
解析得到的笔表 `pens`，取其任意前缀 `pens.take k` 与整条 `pens` 在同一任意起点 `start` 上比较，
主干 `segmentTrace .main` 输出的已确认段保持前缀关系。 -/
theorem pipeline_main_confirmed_stable_pen_prefix (policy : InitIncludePolicy) (r : PenRule)
    (xs : List (Bar P)) (k : Nat) (start : Nat := 0) (tie : PenTiePolicy := .preferEarlier) :
    let pens := parsePens r (klineNormalize policy xs) tie
    ((segmentTrace .main (pens.take k) start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) :=
  parsePens_main_confirmed_stable_prefix r (klineNormalize policy xs) k start tie

/-- **管线定理 4b（K 线追加条件延拓稳定）**：在同一 `policy`、`r`、`tie` 与任意起点 `start` 下，
当追加 `ys` 后重新取笔仍满足「旧笔表是新笔表的前缀」（`hpref`）时，主干 `segmentTrace .main` 输出的
已确认段保持前缀关系。本定理带显式笔前缀前提 `hpref`，不声称原始 K 线追加后无条件保持稳定。 -/
theorem pipeline_main_confirmed_stable_kline_of_pen_prefix (policy : InitIncludePolicy)
    (r : PenRule) (xs ys : List (Bar P)) (start : Nat := 0)
    (tie : PenTiePolicy := .preferEarlier)
    (hpref : parsePens r (klineNormalize policy xs) tie <+:
      parsePens r (klineNormalize policy (xs ++ ys)) tie) :
    ((segmentTrace .main (parsePens r (klineNormalize policy xs) tie) start).filter
        fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main (parsePens r (klineNormalize policy (xs ++ ys)) tie) start).filter
        fun s => s.endedBy.isSome) := by
  obtain ⟨extra, heq⟩ := hpref
  have ch : (parsePens r (klineNormalize policy xs) tie ++ extra).IsChain penLinks := by
    rw [heq]
    exact parsePens_klineNormalize_isChain_links policy r (xs ++ ys) tie
  have hg : ∀ d', penGeometry d' (parsePens r (klineNormalize policy xs) tie ++ extra) := by
    rw [heq]
    exact parsePens_klineNormalize_penGeometry policy r (xs ++ ys) tie
  have h := segmentTrace_main_confirmed_stable_append
    (parsePens r (klineNormalize policy xs) tie) extra start ch hg
  rwa [heq] at h

/-- 非主配置（`cfg ≠ .main`）在主干 `segmentBase` 上的全记录等式（采用 `segmentBase` 默认取早破平策略）。 -/
theorem pipeline_nonmain_m4_exact (policy : InitIncludePolicy) (r : PenRule)
    (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (xs : List (Bar P)) (start : Nat := 0) :
    ((segmentBase policy r start cfg).build xs).seq.items =
      (segmentTrace cfg (parsePens r (klineNormalize policy xs)) start).map Segment.toSeg := by
  simpa [segmentBase] using
    parseSegments_nonmain_eq_map_toSeg cfg hnm (parsePens r (klineNormalize policy xs)) start

end Chan.Proofs.SegLand
