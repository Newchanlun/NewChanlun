module

public import Chan.Defs.Base.Kline

@[expose] public section

namespace ChanTest.KlineBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path

/-- 由低、高两价构造一根 K 线。 -/
def bar (lo hi : Nat) (h : lo ≤ hi) : Bar Nat := ⟨lo, hi, h⟩

/-- 输出各项的六个读数，依次是低、高、来源首、来源末、低点下标、高点下标。 -/
def keys (out : List (MergedBar Nat)) : List (List Nat) :=
  out.map (fun m => [m.range.lo, m.range.hi, m.source.first, m.source.last, m.lowAt, m.highAt])

/-! ## 外包线吞掉唯一最高价 -/

/-- 主干 `ChanExplore.outerDropsHigh_found` 搜到的三根：先严格下降，再来一根外包线。 -/
def swallowA : List (Bar Nat) :=
  [bar 1 1 (by decide), bar 0 0 (by decide), bar 0 2 (by decide)]

theorem swallowA_drops_unique_high :
    [keys (klineNormalize ⟨.up⟩ swallowA), keys (klineNormalize ⟨.down⟩ swallowA)] =
      [[[1, 1, 0, 0, 0, 0], [0, 0, 1, 2, 1, 1]], [[1, 1, 0, 0, 0, 0], [0, 0, 1, 2, 1, 1]]] := by
  decide +kernel

/-- 同一现象的非退化版本：三根都不是单价。 -/
def swallowB : List (Bar Nat) :=
  [bar 8 11 (by decide), bar 5 10 (by decide), bar 3 12 (by decide)]

theorem swallowB_drops_unique_high :
    keys (klineNormalize ⟨.up⟩ swallowB) = [[8, 11, 0, 0, 0, 0], [3, 10, 1, 2, 2, 1]] ∧
      (swallowB.map (·.hi)).count 12 = 1 ∧ swallowB.all (fun b => decide (b.hi ≤ 12)) = true ∧
      (klineNormalize ⟨.up⟩ swallowB).all (fun m => decide (m.range.hi < 12)) = true := by
  decide +kernel

/-! ## 在 firstPairIncl 的两根输入上，初始方向改变输出 -/

def firstPairIncl : List (Bar Nat) := [bar 5 10 (by decide), bar 6 9 (by decide)]

theorem policy_matters_on_first_inclusion :
    [keys (klineNormalize ⟨.up⟩ firstPairIncl), keys (klineNormalize ⟨.down⟩ firstPairIncl)] =
      [[[6, 10, 0, 1, 1, 0]], [[5, 9, 0, 1, 0, 1]]] := by
  decide +kernel

/-! ## 在 growBase 后追加 [4,7]，只改写原末项 -/

def growBase : List (Bar Nat) := [bar 1 5 (by decide), bar 3 8 (by decide)]

theorem append_rewrites_last_only :
    [keys (klineNormalize ⟨.up⟩ growBase),
        keys (klineNormalize ⟨.up⟩ (growBase ++ [bar 4 7 (by decide)]))] =
      [[[1, 5, 0, 0, 0, 0], [3, 8, 1, 1, 1, 1]], [[1, 5, 0, 0, 0, 0], [4, 8, 1, 2, 2, 1]]] := by
  decide +kernel

/-! ## 三根区间的包含关系不传递；给出按所列次序规范化的结果 -/

/-- 第 0、1 根包含，第 1、2 根包含，第 0、2 根不包含。 -/
def nonTransitive : List (Bar Nat) :=
  [bar 2 6 (by decide), bar 1 9 (by decide), bar 3 8 (by decide)]

theorem inclusion_not_transitive :
    hasInclusion (bar 2 6 (by decide)) (bar 1 9 (by decide)) ∧
      hasInclusion (bar 1 9 (by decide)) (bar 3 8 (by decide)) ∧
      ¬ hasInclusion (bar 2 6 (by decide)) (bar 3 8 (by decide)) ∧
      keys (klineNormalize ⟨.up⟩ nonTransitive) = [[3, 9, 0, 2, 2, 1]] := by
  decide +kernel

/-! ## 单调但不单射的取整会制造包含 -/

/-- 把价格除以 4 取整：单调，不保持严格序。 -/
def quarter : Quantizer Nat Nat := ⟨fun p => p / 4, fun h => Nat.div_le_div_right h⟩

def quantInput : List (Bar Nat) := [bar 1 5 (by decide), bar 2 9 (by decide)]

theorem quantizer_does_not_commute :
    (klineNormalize ⟨.up⟩ quantInput).length = 2 ∧
      (klineNormalize ⟨.up⟩ (quantInput.map quarter.mapBar)).length = 1 := by
  decide +kernel

end ChanTest.KlineBasicsWitnesses
