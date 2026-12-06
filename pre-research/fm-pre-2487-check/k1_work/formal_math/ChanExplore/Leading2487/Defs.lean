import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CleanSplitUpper
import Chan.Proofs.RealEndpoints

/-!
# 票 #2487：首三段不成核时前导段处理的候选定义与 `1, 0, 3, 2, 3` 内核求值

本模块基于主干固定提交 `76b852ba9d1aff378247fbde25e6d690de0356e9` 的只读副本，
在探索命名空间 `ChanExplore.Leading2487` 内完成以下定义与内核求值：

1. 段列与共端折线构造器，以及票面例子 `1, 0, 3, 2, 3` 在主干类型 `Chan.Defs.Alt.Zigzag Nat` 下的精确表示
   `b10323`（共 4 段，满足相邻反向、共端折线、真实端价共端；起点 0 不成核，起点 1 成核）。
2. 三大候选族及其全部合理形式化变体：
   - 候选 A（现行，锚死起点）：
     - `ruleA0`：主干现行 `sameLevelRule atDepth sub`（仅作别称，不改主干声明）。
     - `ruleA1`：全层锚死不延伸对照 `anchorStrictAllLevelsRule`（任意层均仅 `[i, i + 3)` 成核时出块）。
   - 候选 B（吸收前导段进入块中）：
     - `ruleB1`：`absorbFirstSeedRule atDepth sub`（目标层取最早首核 `s = firstSeedFrom xs i`，块尾唯一为 `s + 3`，成核窗为 `[s, s + 3)`）。
     - `ruleB2`：`absorbMultiCandidateRule atDepth sub`（目标层允许任意更晚尾核 `[j - 3, j)` 作为合法块，但最早首核 `s + 3` 得高分 `some 1` 且确认，其余得 `some 0` 且不确认）。
     - `ruleB3`：`absorbAtMostOneRule atDepth sub`（目标层至多吸收 1 段前导：起点 `i` 成核取 `i + 3`，否则起点 `i + 1` 成核取 `i + 4`，否则不出块）。
     - `ruleB4`：`absorbFirstSeedAllLevelsRule`（全层按 B1 吸收前导不延伸，用于多级升层对照）。
   - 候选 C（跳过前导段但不吸收进中枢）：
     - `ruleC1a`：`skipStepRule atDepth sub`（逐格跳过，对应旧线 `operation.rs:92-99` 口径 S：成核切 `[i, i + 3)`，不成核且 `i + 3 ≤ xs.length` 切单段前导块 `[i, i + 1)`）。
     - `ruleC1b`：`skipLeadSpanRule atDepth sub`（整段前导合并跳过：先求 `firstSeedFrom xs i`，若为 `some s` 且 `s = i` 则切 `[i, i + 3)`，若 `i < s` 则将整段不成核前导 `[i, s)` 切为独立块，无首核则不切）。
     - `ruleC1c`：`skipUnboundedStepRule atDepth sub`（无余量逐格跳过：成核切 `[i, i + 3)`，不成核且 `i < xs.length` 切 `[i, i + 1)`）。
     - `ruleC1aAll` / `ruleC1bAll` / `ruleC1cAll`：上述三种 C 规则的全层版，用于检验多级升层终止性与上层性质。
     - `opScanWindows` 与 `opScanTagged`（形式化 C3）：原生非 `BlockRule` 横向扫描模型，忠实复现 `operation.rs:84-100` 的中枢窗口列表与「连接段 / 中枢块」双标签流。
3. 辅助切点塔构造器与各候选在 `b10323` 上的统一内核求值定理。
-/

namespace ChanExplore.Leading2487

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.RealEndpoints

universe u

section Helpers

variable {P : Type u} [LinearOrder P]

/-- 由索引、方向与有序两端价构造段，入口价与出口价按方向取端点（向上取 `lo -> hi`，向下取 `hi -> lo`）。 -/
def mkSeg (idx : Nat) (d : Dir) (lo hi : P) (hle : lo ≤ hi) : Seg P :=
  let b : Bar P := ⟨lo, hi, hle⟩
  let sp : Span := ⟨idx, idx, Nat.le_refl idx⟩
  match d with
  | .up => ⟨.up, b, sp, lo, hi, ⟨le_refl lo, hle⟩, ⟨hle, le_refl hi⟩⟩
  | .down => ⟨.down, b, sp, hi, lo, ⟨hle, le_refl hi⟩, ⟨le_refl lo, hle⟩⟩

/-- 从自然数价格折线点列生成段列：相邻两点不相等时生成对应方向段，相等时按向上平段生成。 -/
def segsOfPricesAux (idx : Nat) : List Nat → List (Seg Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    let s : Seg Nat :=
      if h : a < b then mkSeg idx .up a b (Nat.le_of_lt h)
      else if h2 : b < a then mkSeg idx .down b a (Nat.le_of_lt h2)
      else mkSeg idx .up a a (Nat.le_refl a)
    s :: segsOfPricesAux (idx + 1) (b :: rest)

/-- 从自然数价格点列生成段列（索引自 0 起）。 -/
def segsOfPrices (ps : List Nat) : List (Seg Nat) :=
  segsOfPricesAux 0 ps

/-- 从带方向和闭区间端点的列表生成自然数段列（支持非共端跳空输入）。 -/
def segsOfSpecsAux (idx : Nat) : List (Dir × Nat × Nat) → List (Seg Nat)
  | [] => []
  | (d, lo, hi) :: rest =>
    let s : Seg Nat :=
      if h : lo ≤ hi then mkSeg idx d lo hi h
      else mkSeg idx d hi lo (Nat.le_of_not_ge h)
    s :: segsOfSpecsAux (idx + 1) rest

/-- 从 `(方向, lo, hi)` 规范表生成段列。 -/
def segsOfSpecs (specs : List (Dir × Nat × Nat)) : List (Seg Nat) :=
  segsOfSpecsAux 0 specs

/-- 构造空塔（0 层完成层，满足 `LevelTower` 全部约束）。 -/
def emptyTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    LevelTower r dir base where
  partition := ⟨[], by simp⟩
  anchored := by intro row h; simp at h
  realized := rfl

/-- 构造单层切点塔的通用辅助函数。 -/
def mkOneRowTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P)
    (row : CutChain base.items.length)
    (h0 : row.anchoredZero)
    (hr : (realize dir (Stage.bottom base) [row.marks]).isSome = true) :
    LevelTower r dir base where
  partition := ⟨[row], by simp⟩
  anchored := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact h0
  realized := hr

/-- 构造单层局部规范分解的辅助函数。 -/
def mkOneRowCanonical (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P)
    (row : CutChain base.items.length)
    (h0 : row.anchoredZero)
    (hr : (realize dir (Stage.bottom base) [row.marks]).isSome = true)
    (hv : ValidDecomp (mkOneRowTower r dir base row h0 hr) = true)
    (hc : IsLocalCanonical (mkOneRowTower r dir base row h0 hr) = true) :
    LocalCanonicalDecomp r dir base :=
  ⟨mkOneRowTower r dir base row h0 hr, hv, hc⟩

end Helpers

section Example10323

/-- 票面例子 `1, 0, 3, 2, 3` 的原始段列（4 段）。 -/
def xs10323 : List (Seg Nat) := segsOfPrices [1, 0, 3, 2, 3]

/-- 票面例子 `1, 0, 3, 2, 3` 对应的严格交替序列 `AltSeq Nat`。 -/
def alt10323 : AltSeq Nat := ⟨xs10323, by decide +kernel⟩

/-- 票面例子 `1, 0, 3, 2, 3` 对应的严格共端折线 `Zigzag Nat`。 -/
def b10323 : Zigzag Nat := ⟨alt10323, by decide +kernel⟩

/-- 内核确认 `b10323` 的全部输入结构：
共 4 段，各段方向与闭区间分别为
段 0：向下 `[0, 1]`（端价 `1 -> 0`）；
段 1：向上 `[0, 3]`（端价 `0 -> 3`）；
段 2：向下 `[2, 3]`（端价 `3 -> 2`）；
段 3：向上 `[2, 3]`（端价 `2 -> 3`）；
同时满足严格交替、共端折线与真实端价共端 `TrueJoined`；
且起点 0 首三段不成核、起点 1 三段成核（中枢核为严格非退化区间 `[2, 3]`）、`firstSeedFrom xs10323 0 = some 1`。 -/
theorem b10323_structure_and_seeds :
    b10323.val.items.length = 4 ∧
    (b10323.val.items.map fun s => (s.dir, s.range.lo, s.range.hi, s.entry, s.exit)) =
      [(.down, 0, 1, 1, 0), (.up, 0, 3, 0, 3), (.down, 2, 3, 3, 2), (.up, 2, 3, 2, 3)] ∧
    TrueJoined b10323.val.items ∧
    CanSeedCenter b10323.val.items 0 = false ∧
    Center.window? b10323.val.items 0 3 = none ∧
    CanSeedCenter b10323.val.items 1 = true ∧
    (Center.window? b10323.val.items 1 4).map (fun z => (z.core.lo, z.core.hi)) = some (2, 3) ∧
    firstSeedFrom b10323.val.items 0 = some 1 := by
  unfold TrueJoined
  decide +kernel

end Example10323

section CandidateRules

/-! ### 候选族 A：现行（锚死起点，首三段不成核则不切） -/

/-- 候选 A0：主干现行同级别分解规则 `Chan.Defs.Level.sameLevelRule`。 -/
abbrev ruleA0 (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} :=
  sameLevelRule atDepth sub

/-- 候选 A1：全层锚死不延伸对照规则（所有层均仅当 `[i, i + 3)` 成核时给出 `[i, i + 3)`）。 -/
def ruleA1 : BlockRule.{u} where
  rank _ xs _ i j :=
    if j == i + 3 && (Center.window? xs i j).isSome then some 0 else none
  confirmed _ xs _ i j :=
    j == i + 3 && (Center.window? xs i j).isSome

/-! ### 候选族 B：吸收前导段进入块中 -/

/-- 候选 B1：吸收前导（最早首核单一合法尾）。
目标层从 `i` 查找最早成核位置 `s = firstSeedFrom xs i`，将 `[i, s + 3)` 闭合为一块并立即确认；
成核窗口为块尾三段 `[s, s + 3)`。 -/
def ruleB1 (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => if j == s + 3 then some 0 else none
      | none => none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => j == s + 3
      | none => false
    else false

/-- 候选 B2：吸收前导（尾三段成核多候选举优版）。
目标层允许任意满足 `i + 3 ≤ j ≤ xs.length` 且尾三段 `[j - 3, j)` 成核的块 `[i, j)` 作为合法块：
最早首核 `j = s + 3` 得最高分 `some 1` 并立即确认，更晚的尾核块得 `some 0` 且不确认。
在局部规范塔下与 B1 选出相同切点，但 `ValidDecomp` 合法分解空间严格更宽。 -/
def ruleB2 (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      if i + 3 ≤ j && j ≤ xs.length && (Center.window? xs (j - 3) j).isSome then
        match firstSeedFrom xs i with
        | some s => if j == s + 3 then some 1 else some 0
        | none => none
      else none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => j == s + 3
      | none => false
    else false

/-- 候选 B3：至多吸收 1 段前导版。
目标层先检查起点 `i` 是否成核（成核取 `i + 3`），否则检查起点 `i + 1` 是否成核（成核取 `i + 4`），
两者皆不成核则不出块。反映共端折线 `Zigzag` 上前导不成核段至多 1 段的几何界。 -/
def ruleB3 (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      if (Center.window? xs i (i + 3)).isSome then
        if j == i + 3 then some 0 else none
      else if (Center.window? xs (i + 1) (i + 4)).isSome then
        if j == i + 4 then some 0 else none
      else none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      if (Center.window? xs i (i + 3)).isSome then j == i + 3
      else if (Center.window? xs (i + 1) (i + 4)).isSome then j == i + 4
      else false
    else false

/-- 候选 B4：全层最早首核吸收版（任意层均按 B1 吸收前导不延伸，不设深度天花板）。 -/
def ruleB4 : BlockRule.{u} where
  rank _ xs _ i j :=
    match firstSeedFrom xs i with
    | some s => if j == s + 3 then some 0 else none
    | none => none
  confirmed _ xs _ i j :=
    match firstSeedFrom xs i with
    | some s => j == s + 3
    | none => false

/-! ### 候选族 C：跳过前导段但不吸收进中枢 -/

/-- 候选 C1a：逐格跳过版（`BlockRule` 直译旧线 `operation.rs:92-99` 口径 S）。
目标层在 `i + 3 ≤ xs.length` 时：若 `[i, i + 3)` 成核则切中枢块 `[i, i + 3)`，
否则切单段前导块 `[i, i + 1)`；其余（剩余不足 3 段）不切。 -/
def ruleC1a (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      if (Center.window? xs i (i + 3)).isSome then
        if j == i + 3 then some 0 else none
      else if i + 3 ≤ xs.length then
        if j == i + 1 then some 0 else none
      else none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      if (Center.window? xs i (i + 3)).isSome then j == i + 3
      else if i + 3 ≤ xs.length then j == i + 1
      else false
    else false

/-- 候选 C1b：整段前导合并跳过版。
目标层先求 `firstSeedFrom xs i`：若存在首核 `s`，当 `s = i` 时切中枢块 `[i, i + 3)`，
当 `i < s` 时将整个不成核前导 `[i, s)` 切为独立连接块；若无后续首核则不切。 -/
def ruleC1b (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s =>
        if s == i then
          if j == i + 3 then some 0 else none
        else
          if j == s then some 0 else none
      | none => none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => if s == i then j == i + 3 else j == s
      | none => false
    else false

/-- 候选 C1c：无余量逐格跳过版。
目标层若 `[i, i + 3)` 成核则切 `[i, i + 3)`，否则只要 `i < xs.length` 就切单段 `[i, i + 1)`。
用于揭示缺少 `i + 3 ≤ xs.length` 或 `firstSeedFrom` 门控时对前缀稳定与全层终止性的破坏。 -/
def ruleC1c (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then sub.rank k xs past i j
    else if k == atDepth then
      if (Center.window? xs i (i + 3)).isSome then
        if j == i + 3 then some 0 else none
      else if i < xs.length then
        if j == i + 1 then some 0 else none
      else none
    else none
  confirmed k xs past i j :=
    if k < atDepth then sub.confirmed k xs past i j
    else if k == atDepth then
      if (Center.window? xs i (i + 3)).isSome then j == i + 3
      else if i < xs.length then j == i + 1
      else false
    else false

/-- 候选 C1a 全层版（任意层均按 C1a 逐格跳过，无深度天花板）。 -/
def ruleC1aAll : BlockRule.{u} where
  rank _ xs _ i j :=
    if (Center.window? xs i (i + 3)).isSome then
      if j == i + 3 then some 0 else none
    else if i + 3 ≤ xs.length then
      if j == i + 1 then some 0 else none
    else none
  confirmed _ xs _ i j :=
    if (Center.window? xs i (i + 3)).isSome then j == i + 3
    else if i + 3 ≤ xs.length then j == i + 1
    else false

/-- 候选 C1b 全层版（任意层均按 C1b 整段前导跳过，无深度天花板）。 -/
def ruleC1bAll : BlockRule.{u} where
  rank _ xs _ i j :=
    match firstSeedFrom xs i with
    | some s =>
      if s == i then
        if j == i + 3 then some 0 else none
      else
        if j == s then some 0 else none
    | none => none
  confirmed _ xs _ i j :=
    match firstSeedFrom xs i with
    | some s => if s == i then j == i + 3 else j == s
    | none => false

/-- 候选 C1c 全层版（任意层均按 C1c 无余量逐格跳过，无深度天花板）。 -/
def ruleC1cAll : BlockRule.{u} where
  rank _ xs _ i j :=
    if (Center.window? xs i (i + 3)).isSome then
      if j == i + 3 then some 0 else none
    else if i < xs.length then
      if j == i + 1 then some 0 else none
    else none
  confirmed _ xs _ i j :=
    if (Center.window? xs i (i + 3)).isSome then j == i + 3
    else if i < xs.length then j == i + 1
    else false

/-! ### 候选 C3：原生非 `BlockRule` 横向口径 S 模型（对照旧线 `operation.rs:84-100`） -/

/-- 双标签横向单元：区分单段连接单元与三段中枢块。 -/
inductive OpUnit where
  | link (idx : Nat)
  | center (start stop : Nat)
  deriving DecidableEq

/-- 忠实复现 `operation.rs:91-100` 的横向口径 S 扫描循环，返回中枢三段窗口列表（左闭右开）。 -/
def opScanWindowsAux {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i : Nat) :
    List (Nat × Nat) :=
  if h : i + 3 ≤ xs.length then
    if (Center.window? xs i (i + 3)).isSome then
      (i, i + 3) :: opScanWindowsAux xs (i + 3)
    else
      opScanWindowsAux xs (i + 1)
  else []
termination_by xs.length - i

/-- 横向口径 S 扫描入口：输出全部三段中枢窗口 `(s, s + 3)`（允许前导与中枢间留空隙）。 -/
def opScanWindows {P : Type u} [LinearOrder P] (xs : List (Seg P)) : List (Nat × Nat) :=
  opScanWindowsAux xs 0

/-- 双标签横向口径 S 扫描：同时显式保留被跳过的前导/连接单元与三段中枢块。 -/
def opScanTaggedAux {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i : Nat) :
    List OpUnit :=
  if h : i + 3 ≤ xs.length then
    if (Center.window? xs i (i + 3)).isSome then
      .center i (i + 3) :: opScanTaggedAux xs (i + 3)
    else
      .link i :: opScanTaggedAux xs (i + 1)
  else []
termination_by xs.length - i

/-- 双标签横向口径 S 扫描入口。 -/
def opScanTagged {P : Type u} [LinearOrder P] (xs : List (Seg P)) : List OpUnit :=
  opScanTaggedAux xs 0

end CandidateRules

section EvalOn10323

private abbrev D : BlockRule := carryNineRule CarryNineParams.default

def row04_10323 : CutChain b10323.val.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩

def row014_10323 : CutChain b10323.val.items.length :=
  ⟨[0, 1, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩

def towerA0_10323 : LevelTower (ruleA0 0 D) .firstSegment b10323.val :=
  emptyTower (ruleA0 0 D) .firstSegment b10323.val

def towerA1_10323 : LevelTower ruleA1 .firstSegment b10323.val :=
  emptyTower ruleA1 .firstSegment b10323.val

def towerB1_10323 : LevelTower (ruleB1 0 D) .firstSegment b10323.val :=
  mkOneRowTower (ruleB1 0 D) .firstSegment b10323.val row04_10323
    (by decide +kernel) (by decide +kernel)

def towerB2_10323 : LevelTower (ruleB2 0 D) .firstSegment b10323.val :=
  mkOneRowTower (ruleB2 0 D) .firstSegment b10323.val row04_10323
    (by decide +kernel) (by decide +kernel)

def towerB3_10323 : LevelTower (ruleB3 0 D) .firstSegment b10323.val :=
  mkOneRowTower (ruleB3 0 D) .firstSegment b10323.val row04_10323
    (by decide +kernel) (by decide +kernel)

def towerB4_10323 : LevelTower ruleB4 .firstSegment b10323.val :=
  mkOneRowTower ruleB4 .firstSegment b10323.val row04_10323
    (by decide +kernel) (by decide +kernel)

def towerC1a_10323 : LevelTower (ruleC1a 0 D) .firstSegment b10323.val :=
  mkOneRowTower (ruleC1a 0 D) .firstSegment b10323.val row014_10323
    (by decide +kernel) (by decide +kernel)

def towerC1b_10323 : LevelTower (ruleC1b 0 D) .firstSegment b10323.val :=
  mkOneRowTower (ruleC1b 0 D) .firstSegment b10323.val row014_10323
    (by decide +kernel) (by decide +kernel)

def towerC1c_10323 : LevelTower (ruleC1c 0 D) .firstSegment b10323.val :=
  mkOneRowTower (ruleC1c 0 D) .firstSegment b10323.val row014_10323
    (by decide +kernel) (by decide +kernel)

def towerC1aAll_10323 : LevelTower ruleC1aAll .firstSegment b10323.val :=
  mkOneRowTower ruleC1aAll .firstSegment b10323.val row014_10323
    (by decide +kernel) (by decide +kernel)

def towerC1bAll_10323 : LevelTower ruleC1bAll .firstSegment b10323.val :=
  mkOneRowTower ruleC1bAll .firstSegment b10323.val row014_10323
    (by decide +kernel) (by decide +kernel)

/-- 全部候选在票面例子 `1, 0, 3, 2, 3`（`b10323`）上的统一内核求值结果。 -/
theorem all_candidates_eval_on_b10323 :
    (ruleA0 0 D).ends 0 b10323.val.items [] 0 = [] ∧
    (ruleA0 0 D).ends 0 b10323.val.items [] 1 = [(4, 0)] ∧
    ValidDecomp towerA0_10323 = true ∧ IsLocalCanonical towerA0_10323 = true ∧
    ValidDecomp towerA1_10323 = true ∧ IsLocalCanonical towerA1_10323 = true ∧
    (ruleB1 0 D).ends 0 b10323.val.items [] 0 = [(4, 0)] ∧
    ValidDecomp towerB1_10323 = true ∧ IsLocalCanonical towerB1_10323 = true ∧
    (ruleB2 0 D).ends 0 b10323.val.items [] 0 = [(4, 1)] ∧
    ValidDecomp towerB2_10323 = true ∧ IsLocalCanonical towerB2_10323 = true ∧
    (ruleB3 0 D).ends 0 b10323.val.items [] 0 = [(4, 0)] ∧
    ValidDecomp towerB3_10323 = true ∧ IsLocalCanonical towerB3_10323 = true ∧
    ValidDecomp towerB4_10323 = true ∧ IsLocalCanonical towerB4_10323 = true ∧
    (ruleC1a 0 D).ends 0 b10323.val.items [] 0 = [(1, 0)] ∧
    (ruleC1a 0 D).ends 0 b10323.val.items [0] 1 = [(4, 0)] ∧
    ValidDecomp towerC1a_10323 = true ∧ IsLocalCanonical towerC1a_10323 = true ∧
    (ruleC1b 0 D).ends 0 b10323.val.items [] 0 = [(1, 0)] ∧
    (ruleC1b 0 D).ends 0 b10323.val.items [0] 1 = [(4, 0)] ∧
    ValidDecomp towerC1b_10323 = true ∧ IsLocalCanonical towerC1b_10323 = true ∧
    ValidDecomp towerC1c_10323 = true ∧ IsLocalCanonical towerC1c_10323 = true ∧
    ValidDecomp towerC1aAll_10323 = true ∧ IsLocalCanonical towerC1aAll_10323 = true ∧
    ValidDecomp towerC1bAll_10323 = true ∧ IsLocalCanonical towerC1bAll_10323 = true ∧
    opScanWindows b10323.val.items = [(1, 4)] ∧
    opScanTagged b10323.val.items = [.link 0, .center 1 4] := by
  decide +kernel

end EvalOn10323

end ChanExplore.Leading2487
