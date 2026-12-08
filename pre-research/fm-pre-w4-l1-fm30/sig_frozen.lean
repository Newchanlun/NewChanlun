module

public import Chan.Defs.Base.Kline

@[expose] public section

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## 辅助定义 -/

/-- 合并 K 线在严格换价下的像：只换值域，来源跨度与极值下标不变。 -/
def mapMergedBar (f : OrderEmb P Q) (b : MergedBar P) : MergedBar Q :=
  ⟨mapBarEmb f b.range, b.source, b.lowAt, b.highAt⟩

/-- 从规范化输出读出下一次包含合并要用的方向：输出不足两项时取初始方向，
否则比较末两项的高点。 -/
def lastDir (policy : InitIncludePolicy) (out : List (MergedBar P)) : Dir :=
  match out.reverse with
  | a :: prev :: _ => if prev.range.hi < a.range.hi then .up else .down
  | _ => policy.initial

/-! ## 一、输出无包含 -/

theorem klineNormalize_inclusionFree (policy : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize policy xs) := by sorry

theorem klineNormalize_adjacent_strict (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain
      (fun a b => a.range.strictUp b.range ∨ a.range.strictDown b.range) := by sorry

theorem not_hasInclusion_iff_strict (a b : Bar P) :
    ¬ hasInclusion a b ↔ a.strictUp b ∨ a.strictDown b := by sorry

/-! ## 二、无包含输入上是恒等；幂等 -/

theorem klineNormalize_singleton (policy : InitIncludePolicy) (x : Bar P) :
    klineNormalize policy [x] = [MergedBar.singleton x 0] := by sorry

theorem klineNormalize_of_inclusionFree (policy : InitIncludePolicy) (xs : List (Bar P))
    (h : xs.IsChain (fun a b => ¬ hasInclusion a b)) :
    klineNormalize policy xs = xs.zipIdx.map (fun p => MergedBar.singleton p.1 p.2) := by sorry

theorem klineNormalize_idempotent_range (p q : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize q ((klineNormalize p xs).map (·.range))).map (·.range) =
      (klineNormalize p xs).map (·.range) := by sorry

theorem klineNormalize_length_eq_iff (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length = xs.length ↔
      xs.IsChain (fun a b => ¬ hasInclusion a b) := by sorry

/-! ## 三、原始根数与来源跨度 -/

theorem klineNormalize_eq_nil_iff (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy xs = [] ↔ xs = [] := by sorry

theorem klineNormalize_length_le (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length ≤ xs.length := by sorry

theorem klineNormalize_rawCount_sum (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ((klineNormalize policy xs).map MergedBar.rawCount).sum = xs.length := by sorry

theorem klineNormalize_source_chain (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain (fun a b => a.source.last + 1 = b.source.first) := by sorry

theorem klineNormalize_head_source (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).head? = some a) : a.source.first = 0 := by
  sorry

theorem klineNormalize_getLast_source (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).getLast? = some a) :
    a.source.last + 1 = xs.length := by sorry

/-! ## 四、极值下标如实 -/

theorem klineNormalize_lowAt (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.lowAt ∧ m.lowAt ≤ m.source.last ∧
      ∃ b, xs[m.lowAt]? = some b ∧ b.lo = m.range.lo := by sorry

theorem klineNormalize_highAt (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.highAt ∧ m.highAt ≤ m.source.last ∧
      ∃ b, xs[m.highAt]? = some b ∧ b.hi = m.range.hi := by sorry

theorem klineNormalize_range_within_raw_hull (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs,
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ b.lo ≤ m.range.lo) ∧
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ m.range.hi ≤ b.hi) := by
  sorry

/-! ## 五、追加一根：只看输出就能续算 -/

theorem klineNormalize_snoc_nil (policy : InitIncludePolicy) (b : Bar P) :
    klineNormalize policy ([] ++ [b]) = [MergedBar.singleton b 0] := by sorry

theorem klineNormalize_snoc_of_inclusion (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      (klineNormalize policy xs).dropLast ++
        [mergePair (lastDir policy (klineNormalize policy xs)) a (MergedBar.singleton b xs.length)] := by
  sorry

theorem klineNormalize_snoc_of_not_inclusion (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : ¬ hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      klineNormalize policy xs ++ [MergedBar.singleton b xs.length] := by sorry

/-! ## 六、前缀稳定 -/

theorem klineNormalize_dropLast_prefix (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).dropLast <+: klineNormalize policy (xs ++ ys) := by sorry

theorem klineNormalize_length_mono (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).length ≤ (klineNormalize policy (xs ++ ys)).length := by sorry

theorem klineNormalize_append_last_source_first (policy : InitIncludePolicy)
    (xs ys : List (Bar P)) (a : MergedBar P)
    (ha : (klineNormalize policy xs).getLast? = some a) :
    ∃ a', (klineNormalize policy (xs ++ ys))[(klineNormalize policy xs).length - 1]? = some a' ∧
      a'.source.first = a.source.first ∧ a.source.last ≤ a'.source.last := by sorry

/-! ## 七、初始方向只在首对包含时起作用 -/

theorem klineNormalize_policy_irrelevant (p q : InitIncludePolicy) (x y : Bar P)
    (rest : List (Bar P)) (h : ¬ hasInclusion x y) :
    klineNormalize p (x :: y :: rest) = klineNormalize q (x :: y :: rest) := by sorry

/-! ## 八、严格换价等变 -/

theorem hasInclusion_mapBarEmb (f : OrderEmb P Q) (a b : Bar P) :
    hasInclusion (mapBarEmb f a) (mapBarEmb f b) ↔ hasInclusion a b := by sorry

theorem mergePair_mapEmb (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) := by sorry

theorem klineNormalize_mapEmb (f : OrderEmb P Q) (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy (xs.map (mapBarEmb f)) =
      (klineNormalize policy xs).map (mapMergedBar f) := by sorry

theorem isInclusionFree_mapMergedBar_iff (f : OrderEmb P Q) (bars : List (MergedBar P)) :
    IsInclusionFree (bars.map (mapMergedBar f)) ↔ IsInclusionFree bars := by sorry

end Chan.Proofs.KlineBasics

set_option pp.universes true
set_option pp.binderTypes true
#check @Chan.Proofs.KlineBasics.mapMergedBar
#check @Chan.Proofs.KlineBasics.lastDir
#check @Chan.Proofs.KlineBasics.klineNormalize_inclusionFree
#check @Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict
#check @Chan.Proofs.KlineBasics.not_hasInclusion_iff_strict
#check @Chan.Proofs.KlineBasics.klineNormalize_singleton
#check @Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree
#check @Chan.Proofs.KlineBasics.klineNormalize_idempotent_range
#check @Chan.Proofs.KlineBasics.klineNormalize_length_eq_iff
#check @Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff
#check @Chan.Proofs.KlineBasics.klineNormalize_length_le
#check @Chan.Proofs.KlineBasics.klineNormalize_rawCount_sum
#check @Chan.Proofs.KlineBasics.klineNormalize_source_chain
#check @Chan.Proofs.KlineBasics.klineNormalize_head_source
#check @Chan.Proofs.KlineBasics.klineNormalize_getLast_source
#check @Chan.Proofs.KlineBasics.klineNormalize_lowAt
#check @Chan.Proofs.KlineBasics.klineNormalize_highAt
#check @Chan.Proofs.KlineBasics.klineNormalize_range_within_raw_hull
#check @Chan.Proofs.KlineBasics.klineNormalize_snoc_nil
#check @Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion
#check @Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion
#check @Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix
#check @Chan.Proofs.KlineBasics.klineNormalize_length_mono
#check @Chan.Proofs.KlineBasics.klineNormalize_append_last_source_first
#check @Chan.Proofs.KlineBasics.klineNormalize_policy_irrelevant
#check @Chan.Proofs.KlineBasics.hasInclusion_mapBarEmb
#check @Chan.Proofs.KlineBasics.mergePair_mapEmb
#check @Chan.Proofs.KlineBasics.klineNormalize_mapEmb
#check @Chan.Proofs.KlineBasics.isInclusionFree_mapMergedBar_iff
