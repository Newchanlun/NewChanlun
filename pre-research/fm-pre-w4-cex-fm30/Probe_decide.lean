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

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize policy xs) := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain
      (fun a b => a.range.strictUp b.range ∨ a.range.strictDown b.range) := by decide

example (a b : Bar P) :
    ¬ hasInclusion a b ↔ a.strictUp b ∨ a.strictDown b := by decide

example (policy : InitIncludePolicy) (x : Bar P) :
    klineNormalize policy [x] = [MergedBar.singleton x 0] := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P))
    (h : xs.IsChain (fun a b => ¬ hasInclusion a b)) :
    klineNormalize policy xs = xs.zipIdx.map (fun p => MergedBar.singleton p.1 p.2) := by decide

example (p q : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize q ((klineNormalize p xs).map (·.range))).map (·.range) =
      (klineNormalize p xs).map (·.range) := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length = xs.length ↔
      xs.IsChain (fun a b => ¬ hasInclusion a b) := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy xs = [] ↔ xs = [] := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).length ≤ xs.length := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ((klineNormalize policy xs).map MergedBar.rawCount).sum = xs.length := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain (fun a b => a.source.last + 1 = b.source.first) := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).head? = some a) : a.source.first = 0 := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P))
    (a : MergedBar P) (h : (klineNormalize policy xs).getLast? = some a) :
    a.source.last + 1 = xs.length := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.lowAt ∧ m.lowAt ≤ m.source.last ∧
      ∃ b, xs[m.lowAt]? = some b ∧ b.lo = m.range.lo := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs, m.source.first ≤ m.highAt ∧ m.highAt ≤ m.source.last ∧
      ∃ b, xs[m.highAt]? = some b ∧ b.hi = m.range.hi := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P)) :
    ∀ m ∈ klineNormalize policy xs,
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ b.lo ≤ m.range.lo) ∧
      (∃ i b, m.source.first ≤ i ∧ i ≤ m.source.last ∧ xs[i]? = some b ∧ m.range.hi ≤ b.hi) := by decide

example (policy : InitIncludePolicy) (b : Bar P) :
    klineNormalize policy ([] ++ [b]) = [MergedBar.singleton b 0] := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      (klineNormalize policy xs).dropLast ++
        [mergePair (lastDir policy (klineNormalize policy xs)) a (MergedBar.singleton b xs.length)] := by decide

example (policy : InitIncludePolicy) (xs : List (Bar P))
    (b : Bar P) (a : MergedBar P) (ha : (klineNormalize policy xs).getLast? = some a)
    (h : ¬ hasInclusion a.range b) :
    klineNormalize policy (xs ++ [b]) =
      klineNormalize policy xs ++ [MergedBar.singleton b xs.length] := by decide

example (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).dropLast <+: klineNormalize policy (xs ++ ys) := by decide

example (policy : InitIncludePolicy) (xs ys : List (Bar P)) :
    (klineNormalize policy xs).length ≤ (klineNormalize policy (xs ++ ys)).length := by decide

example (policy : InitIncludePolicy)
    (xs ys : List (Bar P)) (a : MergedBar P)
    (ha : (klineNormalize policy xs).getLast? = some a) :
    ∃ a', (klineNormalize policy (xs ++ ys))[(klineNormalize policy xs).length - 1]? = some a' ∧
      a'.source.first = a.source.first ∧ a.source.last ≤ a'.source.last := by decide

example (p q : InitIncludePolicy) (x y : Bar P)
    (rest : List (Bar P)) (h : ¬ hasInclusion x y) :
    klineNormalize p (x :: y :: rest) = klineNormalize q (x :: y :: rest) := by decide

example (f : OrderEmb P Q) (a b : Bar P) :
    hasInclusion (mapBarEmb f a) (mapBarEmb f b) ↔ hasInclusion a b := by decide

example (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) := by decide

example (f : OrderEmb P Q) (policy : InitIncludePolicy) (xs : List (Bar P)) :
    klineNormalize policy (xs.map (mapBarEmb f)) =
      (klineNormalize policy xs).map (mapMergedBar f) := by decide

example (f : OrderEmb P Q) (bars : List (MergedBar P)) :
    IsInclusionFree (bars.map (mapMergedBar f)) ↔ IsInclusionFree bars := by decide

end Chan.Proofs.KlineBasics
