module

public import Chan.Defs.Level.CarryNine

@[expose] public section

namespace Chan.Defs.Level

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center

universe u

variable {P : Type u} [LinearOrder P]

/-- 洁净九段判定：检验 `seed` 处满足 `nineAt xs seed`，且按 3+3+3 分段的三组
`[seed, seed + 3)`、`[seed + 3, seed + 6)`、`[seed + 6, seed + 9)`
在主干闭区间口径（端点相切算相交）下各自满足 `Center.CanSeedCenter`。
首组成核已由 `nineAt` 的九段窗口蕴含，三组在此仍显式合取；与旧教义严格不等口径的差异登记于 #2476。

[033:16] 例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。
-/
def cleanNineAt (xs : List (Seg P)) (seed : Nat) : Bool :=
  nineAt xs seed &&
    Center.CanSeedCenter xs seed &&
    Center.CanSeedCenter xs (seed + 3) &&
    Center.CanSeedCenter xs (seed + 6)

/-- 检验从块首 `i` 找到的首核 `s = firstSeedFrom xs i` 是否满足 `cleanNineAt xs s`；
若不存在首核则返回 `false`。 -/
def isCleanNineUpgradeAt (xs : List (Seg P)) (i : Nat) : Bool :=
  (firstSeedFrom xs i).any (cleanNineAt xs)

/-- `cleanSplitRule` 的状态机，由 `BlockRule` 传入的既往块首列表 `past` 重建当前块首所处阶段：
- `fresh`：初始态，按首核窗口执行正常判定；
- `mid e2 e3`：已完成洁净三分的首块，待输出中块 `[i, e2)`，并记录末块右开边界 `e3`；
- `last e3`：已完成洁净三分的中块，待输出末块 `[i, e3)`；
- `invalid`：状态转移校验失败的吸收态，后续评分恒为 `none`。 -/
inductive CleanSplitState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

/-- 沿相邻块首 `cur` 到 `next` 单步推进状态机：
- 若不满足 `cur < next ∧ next ≤ xs.length`，或当前处于 `invalid`，转入 `invalid`；
- `mid e2 e3` 遇 `next = e2` 转入 `last e3`，否则转入 `invalid`；
- `last e3` 遇 `next = e3` 回到 `fresh`，否则转入 `invalid`；
- `fresh` 下查首核 `s = firstSeedFrom xs cur`（无首核则转入 `invalid`）：
  - 若 `Center.window? xs s (s + 9)` 有值且 `cleanNineAt xs s = true`，`next = s + 3` 时转入 `mid (s + 6) (s + 9)`，否则转入 `invalid`；
  - 若 `Center.window? xs s (s + 9)` 有值且 `cleanNineAt xs s = false`（含某组不成核的 `nineAt` 升级与普通九段封顶），`next = s + 9` 时保持 `fresh`，否则转入 `invalid`；
  - 若 `Center.window? xs s (s + 9)` 为 `none`，在 `s + extRun xs s < xs.length`（首核已在当前段列脱核）时保持 `fresh`，否则转入 `invalid`。
最后一道门只约束从 `fresh` 出发的步进：若已找到首核且其九段同核窗口不成立，只有首核已脱核才允许该步保持 `fresh`；从 `last e3` 合法走到 `e3` 则直接回到 `fresh`。该门是相对现行默认档新增的，
用以保护任意段列上的前缀延拓稳定（研究与独审见 #2476）；该门会让某些不在规范走法上的历史
（例如首核未脱核即提前步进的 7 段反例）落入 `invalid`，从而失去现行默认档仍给出的评分。 -/
def stepCleanSplitState (xs : List (Seg P)) (st : CleanSplitState) (cur next : Nat) :
    CleanSplitState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if cleanNineAt xs s then
          if next == s + 3 then .mid (s + 6) (s + 9) else .invalid
        else
          if next == s + 9 then .fresh else .invalid
      else
        if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿升序块首链逐对调用 `stepCleanSplitState` 推进状态机；链长不足 2 时返回当前状态。 -/
def walkCleanSplitState (xs : List (Seg P)) : CleanSplitState → List Nat → CleanSplitState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkCleanSplitState xs (stepCleanSplitState xs st cur next) (next :: rest)

/-- 将 `BlockRule` 传入的逆序既往块首 `past` 反转并拼上当前块首 `i`，从 `fresh` 出发调用 `walkCleanSplitState` 重建当前状态。 -/
def evalCleanSplitState (xs : List (Seg P)) (past : List Nat) (i : Nat) : CleanSplitState :=
  walkCleanSplitState xs .fresh (past.reverse ++ [i])

/-- `cleanSplitRule` 的块类别判定（`some 1` 表示升级或途径二，`some 0` 表示普通九段封顶或未满九段脱核，`none` 表示不合法）：
- 越界（`j > xs.length` 或 `j ≤ i`）或重建状态为 `invalid` 时返回 `none`；
- 状态为 `mid e2 _` 时，在 `j = e2` 处返回 `some 1`，其余返回 `none`；
- 状态为 `last e3` 时，在 `j = e3` 处返回 `some 1`，其余返回 `none`；
- 状态为 `fresh` 时先求首核 `seed = firstSeedFrom xs i` 并要求 `seed + 3 ≤ j`：
  - 若 `cleanNineAt xs seed = true`，在 `j = seed + 3` 处返回 `some 1`（首核之前的前导段并入首块），其余返回 `none`；
  - 否则按现行默认档 `CarryNineParams.default` 的相同分支次序判定九段封顶与 `nineAt`、未满九段途径二（`earlyTimingPullback` 与 `blockExtWithin 9`）、以及单段脱核（`¬ z.extendsWith leave`）。 -/
def cleanSplitClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalCleanSplitState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some seed =>
      if j < seed + 3 then none
      else
        let cap := seed + 9
        if cleanNineAt xs seed then
          if j == seed + 3 then some 1 else none
        else if cap ≤ j && (Center.window? xs seed cap).isSome then
          if j != cap then none
          else if nineAt xs seed then some 1 else some 0
        else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
        else if cap ≤ j then none
        else
          match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- `cleanSplitRule` 的优先级打分：首个 `cleanSplitClass` 为 `some 1` 的候选块尾得 `some 2`，
更靠后的 `some 1` 候选得 `some 1`，`some 0` 候选得 `some 0`，`none` 得 `none`。 -/
def cleanSplitScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match cleanSplitClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => cleanSplitClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- `cleanSplitRule` 的在线确认标志：得分为 `some 2` 的候选立即确认；
此外在重建状态为 `fresh`、满足 `atCarryCap CarryNineParams.default xs i j`、且更早位置没有 `cleanSplitClass` 为 `some 1` 的候选时也予确认。 -/
def cleanSplitConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  cleanSplitScore xs past i j == some 2 ||
    (evalCleanSplitState xs past i == .fresh &&
      atCarryCap CarryNineParams.default xs i j &&
      !(List.range j).any (fun t => cleanSplitClass xs past i t == some 1))

/-- 洁净九段三分块规则实例，与现行 `carryNineRule` 并列，不替换现行也不设为默认。
现行规则把九段升级块记成上一层的一个单位；本规则在三组都成核时把它记成三个单位。

运行行为：
- 依赖 `BlockRule` 的逆序既往块首列表 `past`，经 `evalCleanSplitState` 重建当前阶段；
- 在 `fresh` 状态下，若首核 `s = firstSeedFrom xs i` 处九段同核窗口成立、`nineAt xs s` 成立，
  且 `[s, s + 3)`、`[s + 3, s + 6)`、`[s + 6, s + 9)` 按主干闭区间 `Center.CanSeedCenter` 各自成核
  （即 `cleanNineAt xs s = true`），则把这九段（连同首核之前的前导段并入首块）依次切成
  `[i, s + 3)`、`[s + 3, s + 6)`、`[s + 6, s + 9)` 三块；
- 在 `fresh` 状态下，若从块首 `i` 找到首核 `s` 且 `cleanNineAt xs s = false`（`nineAt xs s` 不成立，或三组中有一组不成核），则不触发三分，按现行默认档的类别判定处理；
  其中九段同核窗口成立的情形仍记成一块 `[i, s + 9)`；
- 九段之后的重启沿用现行的 `RestartPolicy.afterNine`：三块走完后状态回到 `fresh`，从 `s + 9` 重新起算，
  不在第 12 段、第 15 段继续绑定旧核切块；
- 层深参数 `k` 在判定中不被区分，各层共用同一规则体。

与现行默认档 `carryNineRule CarryNineParams.default` 的关系（研究与独审见 #2476）：
- 当 `evalCleanSplitState xs past i = .fresh` 且 `isCleanNineUpgradeAt xs i = false` 两个前件同时成立时，
  对每个候选块尾 `j`，本规则与现行默认档给出相同的 `rank` 与 `confirmed`；
- 在任意历史 `past` 的规则接口层面上，二者并不无条件相等：从 `fresh` 步进时，若已找到首核且其九段同核窗口不成立，
  只有首核已脱核才允许该步保持 `fresh`；从 `last e3` 走到 `e3` 则直接回到 `fresh`。
  这道门会让某些不在规范走法上的历史（例如 #2476 独审 R2 的 7 段反例）落入 `invalid`，从而失去现行默认档仍给出的评分。

[033:16] 例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。
-/
def cleanSplitRule : BlockRule.{u} where
  rank _ xs past i j := cleanSplitScore xs past i j
  confirmed _ xs past i j := cleanSplitConfirmed xs past i j

end Chan.Defs.Level
