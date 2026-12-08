import Enum30
import Mathlib.Data.List.Chain


open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Proofs.KlineBasics
namespace FM30
variable {P : Type} [LinearOrder P]

/- 第二遍的坐标指向第一遍的输出项。将跨度首、跨度末、低点、高点分别解引用。 -/
def liftToRaw (z : List (MergedBar P)) (b : MergedBar P) : Option (MergedBar P) := do
  let s ← z[b.source.first]?
  let e ← z[b.source.last]?
  let l ← z[b.lowAt]?
  let h ← z[b.highAt]?
  if ordered : s.source.first ≤ e.source.last then
    return ⟨b.range, ⟨s.source.first, e.source.last, ordered⟩, l.lowAt, h.highAt⟩
  else none

/- 只把草稿第一、五条作为前提，检验更强结论是否真是这二者的直接推论。 -/
example (p q : InitIncludePolicy) (xs : List (Bar P))
    (hfree : IsInclusionFree (klineNormalize p xs))
    (hid : ∀ ys : List (Bar P), ys.IsChain (fun a b => ¬ hasInclusion a b) →
      klineNormalize q ys = ys.zipIdx.map (fun t => MergedBar.singleton t.1 t.2)) :
    let z := klineNormalize p xs
    klineNormalize q (z.map (·.range)) =
      (z.map (·.range)).zipIdx.map (fun t => MergedBar.singleton t.1 t.2) := by
  apply hid
  exact (List.isChain_map _).mpr hfree

/- 不重排时，一次真合并已经足以使来源不同。 -/
example :
    let xs : List (Bar Nat) := [⟨0,3,by decide⟩,⟨1,2,by decide⟩]
    let z := klineNormalize ⟨.up⟩ xs
    klineNormalize ⟨.down⟩ (z.map (·.range)) ≠ z := by decide +kernel

def strongTest (prices : List P) : IO Unit := do
  let bs := bars prices
  let mut total := 0
  for n in [:6] do
    for xs in words bs n do
      for p in policies do
        let z := klineNormalize p xs
        for q in policies do
          let twice := klineNormalize q (z.map (·.range))
          unless twice == z.zipIdx.map (fun t => MergedBar.singleton t.1.range t.2)
              && twice.mapM (liftToRaw z) == some z do
            throw (IO.userError s!"幂等强化式反例，组 {total}")
          total := total+1
  IO.println s!"强幂等 {prices.length} {total}"
  let ms := fieldPool bs
  let mut cases := 0
  for n in [:3] do
    for xs in words ms n do
      for p in policies do
        let canonical := xs.map (fun m => MergedBar.singleton m.range 0)
        unless lastDir p xs == lastDir p canonical do throw (IO.userError "字段改变方向")
        cases := cases+1
  IO.println s!"乱填字段读方向 {prices.length} {cases}"
end FM30

def main : IO Unit := do
  FM30.strongTest (List.finRange 4)
  FM30.strongTest ((List.finRange 3).map OrderDual.toDual)
