module

public import Chan.Defs.Base.Instance

/-!
# 成笔饱和预算 `2n² + 1` 的有限域穷举（#2321 收口，Refs #2557）

本模块对应票 #2321 独审文件 `Exhaustive.lean`，按主干 `ChanExplore` 的有界探索做法
提供在三价档（`0`、`1`、`2`，共 6 种闭区间）上检验四条笔规则
（`oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule newPenRule`）
与两种破平策略（`preferEarlier`、`preferLater`）共 8 种组合的纯函数穷举器，
并用内核定理锁定缩小范围的穷举读数。

重要边界：本模块的有限域穷举只覆盖指定长度与三价档输入，不构成对任意长度或任意合并跨度的一般证明。
历史程序在长度 0 至 6 的全部 55,987 串上共运行 447,896 次（未见反例且实测修补步数上界为 1）。
本模块在七步闸门构建预算内以两个内核定理覆盖：
1. 长度 0 至 3 的全部串（`1 + 6 + 36 + 216 = 259` 串，共 `2,072` 次运行）全部收敛至不动点；
2. 长度 0 至 6 的全部相邻无包含串（`1 + 6 + 12 + 30 + 74 + 184 + 456 = 763` 串，共 `6,104` 次运行）
   全部收敛至不动点，最大实测修补步数为 1，且恰有 `1,976` 次运行发生 1 步修补（其余 0 步）。
两域重叠 392 次（长度 0 至 3 的 49 条相邻无包含串）；余下长度 4 至 6 且至少一对相邻区间有包含的 440,112 次不在内核定理内，可在包外用 `lake env lean --run` 调用 `summarizeAllForLen` 复跑。
-/

@[expose] public section

namespace ChanExplore.PenBudgetExhaustive

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

/-- 三价档 `0, 1, 2` 上的全部 6 种闭区间。 -/
def alphabet : List (Bar Int) :=
  [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)].map fun (a, b) =>
    ⟨a, max a b, le_max_left _ _⟩

/-- 参与穷举的四条主干笔规则。 -/
def testedRules : List PenRule :=
  [oldPenRule, newPenRule, sixBarPenRule, disjointFractalPenRule newPenRule]

/-- 参与穷举的两种破平策略。 -/
def testedTies : List PenTiePolicy :=
  [.preferEarlier, .preferLater]

/-- 生成长度为 `n` 的全部三价档区间序列（共 `6^n` 条）。 -/
def words : Nat → List (List (Bar Int))
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => alphabet.map (· :: w)

/-- 生成长度为 `n` 的全部相邻无包含三价档区间序列。 -/
def inclusionFreeWords : Nat → List (List (Bar Int))
  | 0 => [[]]
  | 1 => alphabet.map (fun b => [b])
  | n + 2 =>
    (inclusionFreeWords (n + 1)).flatMap fun w =>
      match w with
      | [] => []
      | head :: _ =>
        (alphabet.filter fun b => !decide (hasInclusion b head)).map (· :: w)

/-- 单次运行：返回 `(实际修补步数, penPivots 输出是否已达 penRepair 不动点)`。 -/
def runOnce (bars : List (MergedBar Int)) (r : PenRule) (t : PenTiePolicy) : Nat × Bool :=
  let fs := scanLocalFractals bars
  let edge := fun a b => decide (ValidPenPair r bars a b)
  let s := fs.foldl (penPivots.stepPivots edge) []
  let init := (s.head?.map fun c => (c.first.1 :: c.first.2).reverse).getD []
  let budget := 2 * fs.length ^ 2 + 1
  let rec walk : Nat → List (LocalFractal Int) → Nat
    | 0, _ => 0
    | n + 1, xs =>
      match penPivots.penRepair t edge fs none xs with
      | none => 0
      | some ys => walk n ys + 1
  (walk budget init, (penPivots.penRepair t edge fs none (penPivots r bars t)).isNone)

/-- 有限域穷举汇总读数。 -/
structure BudgetStats where
  runs : Nat
  fails : Nat
  maxSteps : Nat
  changed : Nat
  deriving DecidableEq, Repr

/-- 在给定序列集合上对全部 8 组 `(规则, 破平)` 汇总穷举读数。 -/
def summarizeWords (ws : List (List (Bar Int))) : BudgetStats :=
  ws.foldl (init := ⟨0, 0, 0, 0⟩) fun acc w =>
    let bs := w.zipIdx.map fun (b, i) => MergedBar.singleton b i
    testedRules.foldl (init := acc) fun acc1 r =>
      testedTies.foldl (init := acc1) fun st t =>
        let (k, ok) := runOnce bs r t
        ⟨st.runs + 1,
         if ok then st.fails else st.fails + 1,
         max st.maxSteps k,
         if k > 0 then st.changed + 1 else st.changed⟩

/-- 对长度 `n` 的全部 `6^n` 条三价档序列汇总穷举读数。 -/
def summarizeAllForLen (n : Nat) : BudgetStats :=
  summarizeWords (words n)

/-- 对长度 `n` 的全部相邻无包含三价档序列汇总穷举读数。 -/
def summarizeInclusionFreeForLen (n : Nat) : BudgetStats :=
  summarizeWords (inclusionFreeWords n)

/-- 来源票 #2321（`Exhaustive.lean` 缩小范围内核锁定）。
在三价档、长度 0 至 3 的全部序列（共 `1 + 6 + 36 + 216 = 259` 串、`2,072` 次运行）上，
全部 8 组 `(规则, 破平)` 的 `penPivots` 均收敛至 `penRepair` 不动点（失败数 0）。
本定理仅覆盖长度 0 至 3 的三价档有限域，不构成一般预算定理。 -/
theorem budget_all_words_len_0_to_3 :
    summarizeAllForLen 0 = ⟨8, 0, 0, 0⟩ ∧
    summarizeAllForLen 1 = ⟨48, 0, 0, 0⟩ ∧
    summarizeAllForLen 2 = ⟨288, 0, 0, 0⟩ ∧
    summarizeAllForLen 3 = ⟨1728, 0, 0, 0⟩ := by
  decide +kernel

/-- 来源票 #2321（`Exhaustive.lean` 有效无包含子域内核锁定）。
在三价档、长度 0 至 6 的全部相邻无包含序列（共 `763` 串、`6,104` 次运行）上，
全部 8 组 `(规则, 破平)` 的 `penPivots` 均收敛至 `penRepair` 不动点（失败数 0），
实测最大修补步数为 1，长度 5 与长度 6 分别有 480 次与 1,496 次（合计 1,976 次）发生 1 步修补。
本定理仅覆盖三价档、长度不超过 6 的相邻无包含有限域，不构成一般预算定理。 -/
theorem budget_inclusionFree_len_0_to_6 :
    summarizeInclusionFreeForLen 0 = ⟨8, 0, 0, 0⟩ ∧
    summarizeInclusionFreeForLen 1 = ⟨48, 0, 0, 0⟩ ∧
    summarizeInclusionFreeForLen 2 = ⟨96, 0, 0, 0⟩ ∧
    summarizeInclusionFreeForLen 3 = ⟨240, 0, 0, 0⟩ ∧
    summarizeInclusionFreeForLen 4 = ⟨592, 0, 0, 0⟩ ∧
    summarizeInclusionFreeForLen 5 = ⟨1472, 0, 1, 480⟩ ∧
    summarizeInclusionFreeForLen 6 = ⟨3648, 0, 1, 1496⟩ := by
  decide +kernel

end ChanExplore.PenBudgetExhaustive
