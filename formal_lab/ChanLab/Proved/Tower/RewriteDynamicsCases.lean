module

public import ChanLab.Proved.Tower.RewriteDynamics

/-!
# 切点改写动力学的内核判例与有限视野序型判据（#2634 猜想第一批甲）

本模块提供两部分内容：
1. `decide +kernel` 核验的具体见证：
   - `delayNineWitness14`（14 段 `Zigzag Nat`：`[3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7]`）与
     `delayNineRandomWitness14`（随机抽样所得 14 段 `Zigzag Nat`：`[1, 0, 1, 0, 4, 3, 10, 5, 6, 2, 10, 5, 6, 0, 10]`）：
     均在 13 段前缀上首块尾为 `4`（满足 `4 + 9 = 13 ≤ 13`），延长至 14 段后被途径二改写为 `14` 并获原规则确认，
     证明 `N = 10` 为精确最小常数（`N - 1 = 9` 不成立）；
   - 第 4 条缺口分析中三类终局未覆盖切点（前导段 3 段脱核、后枢满 9 段未停、扩张被块内 9 段界拦截）
     及被前块阻断的内核判例；
2. 基于 `N = 10` 的有限可判定序型延长枚举判据 `neverRewrittenOrderType`（不依赖 `partial`），
   枚举至多 `j + 10 - len` 步的所有共端交替序型延长，作为「永不被改写」的有限可判定候选判据
   （其与稠密无界线性序上永不改写的等价陈述登记在 `ChanLab.Open.Tower.NeverRewrittenOrderType`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- `N - 1 = 9` 的最小 14 段 `Zigzag Nat` 反例（压缩稠密序型 `3,0,2,1,5,4,9,6,8,6,8,6,8,2,7`）。 -/
def delayNineWitness14 : Zigzag Nat :=
  ⟨⟨prices [3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2, 7], by decide +kernel⟩, by decide +kernel⟩

/-- `delayNineWitness14` 的 13 段前缀 `Zigzag Nat`（首块尾为 `4`，满足 `4 + 9 ≤ 13`）。 -/
def delayNineWitness13 : Zigzag Nat :=
  ⟨⟨prices [3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2], by decide +kernel⟩, by decide +kernel⟩

/-- 随机抽样自然命中的 14 段 `N = 9` 反例（`1,0,1,0,4,3,10,5,6,2,10,5,6,0,10`）。 -/
def delayNineRandomWitness14 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 4, 3, 10, 5, 6, 2, 10, 5, 6, 0, 10], by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 缺口第 0 类样例（15 段，有前导段的 3 段脱核块：`seed = 1, stop = 4`）。 -/
def gapCat0Sample15 : Zigzag Nat :=
  ⟨⟨prices [32, 37, 29, 31, 23, 27, 20, 25, 24, 32, 27, 35, 32, 35, 34, 36],
    by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 缺口第 1 类样例（15 段，后枢延伸满 9 段仍未停延且前 9 段无扩张）。 -/
def gapCat1Sample15 : Zigzag Nat :=
  ⟨⟨prices [17, 23, 16, 18, 10, 11, 5, 7, 5, 12, 4, 10, 4, 7, 0, 7],
    by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 缺口第 2 类样例（15 段，前后枢有扩张但被 `blockExtWithin 9` 拦截，因 `extRun 3 = 10`）。 -/
def gapCat2Sample15 : Zigzag Nat :=
  ⟨⟨prices [29, 22, 29, 28, 36, 34, 40, 33, 37, 31, 38, 31, 34, 26, 31, 23],
    by decide +kernel⟩, by decide +kernel⟩

/-- 猜想 4 缺口前块阻断样例（17 段，切点 7 自身已满足 `settledConfirmed`，仅因首块 4 为前导 3 段脱核块而被阻断）。 -/
def gapBlockedSample17 : Zigzag Nat :=
  ⟨⟨prices [9, 7, 15, 12, 18, 17, 18, 13, 16, 15, 22, 20, 26, 24, 25, 22, 26, 22],
    by decide +kernel⟩, by decide +kernel⟩

/-- 价位列构成合法严格交替折线（至少一段，且相邻价位严格升降交替）。 -/
def validZigzagPrices (ps : List Nat) : Bool :=
  match ps with
  | a :: b :: rest => a != b && go (a < b) b rest
  | _ => false
where
  go (prevUp : Bool) (prev : Nat) : List Nat → Bool
    | [] => true
    | x :: xs =>
      (if prevUp then x < prev else prev < x) && go (!prevUp) x xs

/-- 在序型空间中插入一个新秩 `g`（原秩 `≥ g` 统一加 1）并在末尾追加 `g`。 -/
def appendFreshRank (ps : List Nat) (g : Nat) : List Nat :=
  ps.map (fun v => if g ≤ v then v + 1 else v) ++ [g]

/-- 枚举至多 `rem` 步的所有严格交替序型延长，检查从 `i` 起首块尾是否始终为 `j`。 -/
def checkOrderTypeExtensions (i j : Nat) : Nat → Bool → List Nat → Bool
  | 0, _, ps =>
    (walkRow (carryNineRule CarryNineParams.default) 0 (prices ps) [] i).head? == some j
  | rem + 1, nextUp, ps =>
    if (walkRow (carryNineRule CarryNineParams.default) 0 (prices ps) [] i).head? != some j then
      false
    else
      match ps.getLast? with
      | none => true
      | some prev =>
        let top := ps.foldl max 0
        -- 复用已有秩
        let reuseOk := (List.range (top + 1)).all fun x =>
          if (if nextUp then prev < x else x < prev) then
            checkOrderTypeExtensions i j rem (!nextUp) (ps ++ [x])
          else true
        if !reuseOk then false
        else
          -- 插入新秩 `g ∈ [0..top+1]`（原 `prev` 变为 `if g ≤ prev then prev + 1 else prev`）
          (List.range (top + 2)).all fun g =>
            let prev' := if g ≤ prev then prev + 1 else prev
            if (if nextUp then prev' < g else g < prev') then
              checkOrderTypeExtensions i j rem (!nextUp) (appendFreshRank ps g)
            else true

/-- 有限可判定序型延长判据：对合法交替价位列 `ps` 与起点 `i`，
若当前首块尾为 `some j`，则在不超过 `j + 10` 段的全部交替序型延长中检查块尾是否永不被改写。 -/
def neverRewrittenOrderType (ps : List Nat) (i : Nat) : Bool :=
  if !validZigzagPrices ps then false
  else
    let xs := prices ps
    match (walkRow (carryNineRule CarryNineParams.default) 0 xs [] i).head? with
    | none => false
    | some j =>
      if j + 10 ≤ xs.length then true
      else
        match ps.reverse with
        | b :: a :: _ =>
          let nextUp := !(a < b)
          checkOrderTypeExtensions i j (j + 10 - xs.length) nextUp ps
        | _ => false

end

public section

/-- 内核判例（`N = 9` 最短 14 段反例）：13 段前缀上首块尾为 `4`（`4 + 9 = 13 ≤ 13`），
延长至 14 段后被途径二改写为 `14`，且在 14 段上 `carryScore = some 2`、`R.confirmed = true`。 -/
theorem delayNineWitness14_kernel :
    delayNineWitness13.toAltSeq.items <+: delayNineWitness14.toAltSeq.items ∧
    delayNineWitness13.toAltSeq.items.length = 13 ∧
    delayNineWitness14.toAltSeq.items.length = 14 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 delayNineWitness13.toAltSeq.items [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 delayNineWitness14.toAltSeq.items [] 0 = [14] ∧
    carryScore CarryNineParams.default delayNineWitness14.toAltSeq.items [] 0 14 = some 2 ∧
    (carryNineRule CarryNineParams.default).confirmed 0 delayNineWitness14.toAltSeq.items [] 0 14 = true := by
  decide +kernel

/-- 内核判例（随机抽样命中的 14 段 `N = 9` 反例）：13 段前缀首块尾为 `4`，14 段改写为 `14`。 -/
theorem delayNineRandomWitness14_kernel :
    delayNineRandomWitness14.toAltSeq.items.length = 14 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 (delayNineRandomWitness14.toAltSeq.items.take 13) [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 delayNineRandomWitness14.toAltSeq.items [] 0 = [14] := by
  decide +kernel

/-- 内核判例（猜想 4 三类终局未覆盖切点与前块阻断）：
15 段三类未覆盖样例均满足 `stop + 10 ≤ 15` 却 `settledConfirmedRow = []`；
17 段阻断样例切点 `7` 自身 `settledConfirmed = true`，仅因前块 `4` 未确认而被 `settledConfirmedRow` 阻断。 -/
theorem gap_categories_kernel :
    walkRow (carryNineRule CarryNineParams.default) 0 gapCat0Sample15.toAltSeq.items [] 0 = [4, 12] ∧
    firstSeedFrom gapCat0Sample15.toAltSeq.items 0 = some 1 ∧
    settledConfirmedRow 0 gapCat0Sample15.toAltSeq.items = [] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 gapCat1Sample15.toAltSeq.items [] 0 = [4, 14] ∧
    settledConfirmedRow 0 gapCat1Sample15.toAltSeq.items = [] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 gapCat2Sample15.toAltSeq.items [] 0 = [4, 13] ∧
    earlyTimingPullback gapCat2Sample15.toAltSeq.items 0 13 = true ∧
    blockExtWithin 9 (gapCat2Sample15.toAltSeq.items.extract 0 13) = false ∧
    extRun gapCat2Sample15.toAltSeq.items 3 = 10 ∧
    settledConfirmedRow 0 gapCat2Sample15.toAltSeq.items = [] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 gapBlockedSample17.toAltSeq.items [] 0 = [4, 7, 10] ∧
    settledConfirmed 0 gapBlockedSample17.toAltSeq.items [0] 4 7 = true ∧
    settledConfirmedRow 0 gapBlockedSample17.toAltSeq.items = [] := by
  decide +kernel

/-- 内核判例：`neverRewrittenOrderType` 在 `delayNineWitness13`（剩 1 步即到 `4 + 10 = 14`）上准确判 `false`，
而在 15 段三类已终局样例上直接判 `true`。 -/
theorem neverRewrittenOrderType_sanity :
    neverRewrittenOrderType [3, 0, 2, 1, 5, 4, 9, 6, 8, 6, 8, 6, 8, 2] 0 = false ∧
    neverRewrittenOrderType [32, 37, 29, 31, 23, 27, 20, 25, 24, 32, 27, 35, 32, 35, 34, 36] 0 = true := by
  decide +kernel

end

end ChanLab.Tower
