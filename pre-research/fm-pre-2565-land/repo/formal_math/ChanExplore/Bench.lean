module

import ChanExplore.Examples

/-!
# 内核回归用例

小价格格锁定搜索的首个见证、反例谓词和判定次数。大规模计时在聚合模块所述的临时文件中复跑。
-/

namespace ChanExplore

-- 首次包含前只有一根，不能猜方向；向上合并确实保留最高价。
theorem initialContainmentHasNoDirection :
    let path : List (Bar 8) := [⟨0, 0, by decide⟩, ⟨0, 2, by decide⟩,
      ⟨1, 1, by decide⟩, ⟨0, 0, by decide⟩]
    (normalize path).isNone = true := by
  decide

theorem upwardMergeKeepsHigh :
    let path : List (Bar 8) := [⟨0, 0, by decide⟩, ⟨1, 1, by decide⟩, ⟨0, 2, by decide⟩]
    (normalize path).any (fun (normalized, losses) =>
      normalized.map (fun bar => (bar.low.val, bar.high.val)) == [(0, 0), (1, 2)] &&
        losses.isEmpty) = true := by
  decide

-- 空路径只有一条；空价格格上没有正长度路径。
theorem exhaustiveEmptyWitness :
    ((findCounterexample 0 0 (fun _ => False)).witness == some []) = true := by
  decide

theorem exhaustiveEmptyPriceGrid :
    (findCounterexample 1 0 (fun _ => False)).checked = 0 := by
  decide

theorem exhaustiveCompleteCount :
    (findCounterexample 2 2 (fun _ => True)).checked = 9 := by
  decide

theorem exhaustiveStopsAtFirstFailure :
    (findCounterexample 2 3 (fun path => path.all (fun b => b.low == b.high) = true)).checked =
      2 := by
  decide

-- 抽样保持长度，种子可重放，且预算与首次失败都正确计数。
theorem randomWitnessLength :
    ((randomCheck 5 8 2319 4 (fun _ => False)).bind (·.witness)).any
      (fun path => path.length == 5) = true := by
  decide

-- StdGen 的运算体不向下游暴露；两份首条见证定义上相同，无需求值价位。
theorem randomSeedReplay :
    (((randomCheck 5 8 2319 4 (fun _ => False)).bind (·.witness)) ==
      ((randomCheck 5 8 2319 1 (fun _ => False)).bind (·.witness))) = true := by
  exact beq_self_eq_true ((randomCheck 5 8 2319 1 (fun _ => False)).bind (·.witness))

theorem randomStopsAtFirstFailure :
    ((randomCheck 5 8 2319 4 (fun _ => False)).map (·.checked)) = some 1 := by
  decide

theorem randomUsesFullBudget :
    ((randomCheck 5 8 2319 4 (fun _ => True)).map (·.checked)) = some 4 := by
  decide

theorem randomEmptyPriceGrid :
    (randomCheck 5 0 2319 4 (fun _ => True)).isNone = true := by
  decide

theorem randomEmptyWitness :
    (((randomCheck 0 0 2319 1 (fun _ => False)).bind (·.witness)) == some []) = true := by
  decide

theorem outerSearchSmallWitness :
    let result := outerSearch 3 3
    result.checked = 111 ∧
    result.witness.map (List.map fun bar => (bar.low.val, bar.high.val)) =
      some [(1, 1), (0, 0), (0, 2)] ∧
    result.witness.any outerDropsHigh = true := by
  decide +kernel

theorem outerWithTopSearchSmallWitness :
    let result := outerWithTopSearch 4 3
    result.checked = 111 ∧
    result.witness.map (List.map fun bar => (bar.low.val, bar.high.val)) =
      some [(0, 0), (1, 1), (0, 0), (0, 2)] ∧
    result.witness.any (dropsHigh .down true) = true := by
  decide +kernel

theorem touchingSearchSmallWitness :
    let result := touchingSearch 3 4
    result.checked = 139 ∧
    result.witness.map (List.map fun bar => (bar.low.val, bar.high.val)) =
      some [(0, 1), (0, 3), (2, 3)] ∧
    result.witness.any touchingWithoutOverlap = true := by
  decide +kernel

end ChanExplore
