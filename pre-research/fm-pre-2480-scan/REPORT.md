# 票 #2480 预研报告：FM-2296 扫描器循环收紧等价定理与声明改写影响分析

基线提交：`405fb24662acd41e689149b9f3dd318ab6b2e6e9`（`main`）
工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/`

## 一、结论

可以无条件全域收紧：`Chan.Defs.Level.firstBreakOrExpand?` 与 `Chan.Defs.Level.firstOnlineBreakOrExpand?` 的外层扫描循环收紧到 `[z.stop - 1, z.stop]` 两个候选位置后，对任意线序价格 `P : Type`、任意段列 `xs : List (Seg P)`、任意起点 `seed : Nat` 与任意档位 `requireThird : Bool`，在两个分支（第三类分支与扩展分支）及全部返回分量（是否命中、前枢 `z`、离开下标 `k`、离开侧 `side`、块尾 `cutEnd`、扩展标志 `hasExp`、命中分支 `branch`）上与主干现行定义逐点相等。

## 二、收紧版的定义

新定义位于探索模块 `formal_math/ChanExplore/ScanTight2480.lean`（命名空间 `ChanExplore.ScanTight2480`），主干文件保持未改。

### 2.1 离线收紧版 `firstBreakOrExpandTight?`

仅将主干 `Chan/Defs/Level/CarryNine.lean:90-91` 的外层循环
`let start := z.stop - 1` 与 `((List.range (xs.length - start)).map (start + ·)).findSome?`
改写为 `[z.stop - 1, z.stop].findSome?`，其余与主干逐字相同：

```lean
def firstBreakOrExpandTight? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    [z.stop - 1, z.stop].findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none
```

### 2.2 在线收紧版 `firstOnlineBreakOrExpandTight?`

逐前缀调用 `firstBreakOrExpandTight?`，其余与主干 `Chan/Defs/Level/CarryNine.lean:109-112` 逐字相同：

```lean
def firstOnlineBreakOrExpandTight? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    firstBreakOrExpandTight? (xs.take t) seed requireThird
```

### 2.3 结构化收紧版与对照定义

1. `scanHitWithTight?` / `scanHitBTight?`：结构化离线扫描器的收紧版，完整保留 `ScanHit P` 的全部 6 个字段（`z`、`k`、`side`、`cutEnd`、`hasExp`、`branch`）。
2. `onlineScanHitWith?` / `onlineScanHitWithTight?` / `onlineScanHitB?` / `onlineScanHitBTight?`：在线结构化扫描器及其收紧版，同样保留全部 6 个字段。
3. `firstBreakOrExpandTightNoUpper?`：在 `[z.stop - 1, z.stop]` 循环下省去扩展分支已冗余的 `decide (k ≤ z.stop)` 的对照版。
4. `scanHitATight?`（方案甲对照）与 `scanHitS0Tight?`（无门控 S0 对照）。
5. `completesUncappedTight` 与 `noCapRuleTight`：将生产调用方替换为收紧版在线扫描器的对照定义。

## 三、等价定理或反例

离线版与在线版均全域逐点相等，无反例。

### 3.1 证明机制

1. 前枢长度下界：只要 `Center.window? xs seed (seed + extRun xs seed) = some z`，由 `z.cover = z.a :: z.b :: z.c :: z.more` 必有 `3 ≤ z.stop`（`center_stop_ge_three`），故 `z.stop - 1 + 1 = z.stop`，不存在自然数减法下溢。
2. 候选列表前缀对齐：进入外层循环前已有 `xs[z.stop]? = some next`，从而 `z.stop < xs.length`，故 `2 ≤ xs.length - (z.stop - 1)`。因此主干循环列表 `(List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)` 恒等于 `[z.stop - 1, z.stop] ++ rest`（`range_map_split_two`），其中 `rest` 的每个元素 `k` 均满足 `z.stop < k`。
3. 尾部恒为 `none`：对任意 `k > z.stop`：
   - 第三类分支：`Center.thirdAt d xs k` 要求 `z.firstShapeIndex? d xs == some k`，而 `Center.firstShapeIndex?` 定义为 `[z.stop - 1, z.stop].find? (z.thirdShapeAt d xs)`，只可能返回 `z.stop - 1` 或 `z.stop`，因此 `z.thirdAt d xs k = false`（`thirdAt_eq_false_of_gt_stop`）。
   - 扩展分支：主干生产乙方案门控 `gateB` 包含 `decide (k ≤ z.stop)`，当 `z.stop < k` 时恒为 `false`（`gateB_eq_false_of_gt_stop`）。
   - 两分支对 `k > z.stop` 均不命中，故单步判定恒为 `none`（`scanStep_eq_none_of_gt_stop`），尾部 `rest` 对 `findSome?` 无任何影响（`findSome?_append_none`）。
4. 离线版与在线版结论分别如下：
   - 离线版：由 `scanHitBTight?_eq_scanHitB?` 得结构化全分量逐点相等；结合桥接定理 `firstBreakOrExpandTight?_eq_scanHitBTight?` 与主干 `firstBreakOrExpandB_eq_scanHitB`，得 `firstBreakOrExpandTight?_eq_firstBreakOrExpand?`。
   - 在线版：因在线版对每个 `t ∈ List.range (xs.length + 1)` 在前缀 `xs.take t` 上调用离线版，由离线版逐点相等直接推出 `firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?` 与全分量版本 `onlineScanHitBTight?_eq_onlineScanHitB?`。

### 3.2 对照结果汇总

| 对象 | 结论 | 覆盖范围与分量 | 对应定理 |
|---|---|---|---|
| 离线生产版 `firstBreakOrExpand?` | 全域逐点相等 | 任意线序 `P : Type`、任意 `xs`、`seed`、`req`，完整 `Option (Nat × Bool)` | `firstBreakOrExpandTight?_eq_firstBreakOrExpand?` |
| 在线生产版 `firstOnlineBreakOrExpand?` | 全域逐点相等 | 任意线序 `P : Type`、任意 `xs`、`seed`、`req`，完整 `Option (Nat × Bool)` | `firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?` |
| 离线结构化版 `scanHitB?` | 全域逐点相等 | 全部 6 分量（`z, k, side, cutEnd, hasExp, branch`）及命中与否 | `scanHitBTight?_eq_scanHitB?` |
| 在线结构化版 `onlineScanHitB?` | 全域逐点相等 | 在线前缀扫描的全部 6 分量及命中与否 | `onlineScanHitBTight?_eq_onlineScanHitB?` |
| 去冗余上界版 `firstBreakOrExpandTightNoUpper?` | 全域逐点相等 | `[z.stop - 1, z.stop]` 下省去 `decide (k ≤ z.stop)` 仍与主干全域相等 | `firstBreakOrExpandTightNoUpper?_eq_firstBreakOrExpand?` |
| 方案甲对照 `scanHitA?` | 全域逐点相等 | 因 `gateA` 含 `k ≤ z.stop` | `scanHitATight?_eq_scanHitA?` |
| 无门控对照 `scanHitS0?` | 不可收紧（反例） | `ceS0_P1P2` 在 `k = 6 > z.stop = 3` 命中扩展分支，收紧版返回 `none` | `scanHitS0_tight_ne` |

## 四、成立的最强版本

无条件全域逐点相等即为最强版本，不需要限定到单个分支、单个返回分量或交替共端等输入子类。一般化形式由 `scanHitWith?_tight_eq` 给出：对任意满足 `∀ z k, z.stop < k → gate z k = false` 的扩展门控 `gate`，`scanHitWithTight? gate` 与 `scanHitWith? gate` 在全部输入上逐点相等。

另外，`firstBreakOrExpandTightNoUpper?_eq_firstBreakOrExpand?` 表明：将循环收紧为 `[z.stop - 1, z.stop]` 后，扩展分支中的 `decide (k ≤ z.stop)` 亦已完全冗余，保留或删除均全域等价（本文替换试验与语句锁差分以保留 `decide (k ≤ z.stop)`、仅改外层循环两行为准）。

## 五、替换试验与语句锁

### 5.1 替换方式

在独立副本 `/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/build/replace_trial/formal_math/` 中，仅修改 `Chan/Defs/Level/CarryNine.lean:90-91`（见 `logs/replace-trial.patch`）：

```diff
--- Chan/Defs/Level/CarryNine.lean
+++ Chan/Defs/Level/CarryNine.lean
@@ -87,8 +87,7 @@
   let z ← Center.window? xs seed (seed + extRun xs seed)
   let next ← xs[z.stop]?
   if decide (z.extendsWith next) then none else
-    let start := z.stop - 1
-    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
+    [z.stop - 1, z.stop].findSome? fun k => do
       let leave ← xs[k]?
       let back ← xs[k+1]?
```

`firstOnlineBreakOrExpand?` 定义体仅引用 `firstBreakOrExpand?`，无需修改字面。

### 5.2 全内容模块编译结果

对全部 59 个内容模块（`Chan`、`Chan.*`、`ChanTest.*`、`ChanExplore`、`ChanExplore.*`、`ChanDyn.*`、`ChanChallenge.*`）执行 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true` 清编，完整日志见 `logs/replace-trial-build.log`：

- 总计：59 个模块
- 直接通过：55 个模块（含全部 `Chan.Defs.*`、`Chan.Hypotheses.*`、`Chan.Audit.*`、`Chan.Proxy.*`、`Chan.Proofs.CanonicalTowerBase`、`ChanTest.*`、`ChanExplore.*`、`ChanDyn.*`、`ChanChallenge.*`）
- 直接失败：2 个模块（共 5 处，全部在 `Chan/Proofs/`，无任何定义声明或定理陈述需要修改）
- 因依赖被跳过：2 个模块（`Chan.Proofs.CanonicalTowerExistence`、`Chan.Proofs.CanonicalTowerHistory`，均因导入 `Chan.Proofs.InterfaceLaws`）

直接失败清单：

| 模块 | 声明与行号 | 失败类型与原因 | 后续 `decl` PR 所需改法 |
|---|---|---|---|
| `Chan.Proofs.InterfaceLaws` | `firstBreakOrExpand?_mapEmb`（`Chan/Proofs/InterfaceLaws.lean:685`） | `warningAsError`：`simp` 参数 `List.length_map` 未使用（收紧版不再读 `xs.length`） | 从 `simp only [...]` 中删去 `List.length_map` |
| `Chan.Proofs.InterfaceLaws` | `firstBreakOrExpand?_dual`（`Chan/Proofs/InterfaceLaws.lean:1226`） | `warningAsError`：`simp` 参数 `List.length_map` 未使用 | 从 `simp only [...]` 中删去 `List.length_map` |
| `Chan.Proofs.Fm10bExpandBranch` | `firstBreakOrExpandB_eq_scanHitB`（`Chan/Proofs/Fm10bExpandBranch.lean:363`） | 证明目标剩下 `[z.stop - 1, z.stop] = List.map (fun x => z.stop - 1 + x) (List.range (xs.length - (z.stop - 1)))`（模块内 `scanHitB?` 仍为长循环） | 用等价引理（`range_map_split_two` + `findSome?_append_none` + `thirdAt_bounds`）收口，或同步收紧 `scanHitB?` |
| `Chan.Proofs.Fm10bExpandBranch` | `T_tier_unchanged_B`（`Chan/Proofs/Fm10bExpandBranch.lean:607`） | `rfl` 失败：左侧 `firstBreakOrExpand?` 为短循环，右侧对照 `firstBreakOrExpandS0?` 为长循环，不再定义相等 | 改用 `thirdAt_bounds` 与 `findSome?_append_none` 证明（`requireThird = true` 时 `k > z.stop` 两侧皆为 `none`） |
| `Chan.Proofs.Fm10bExpandBranch` | `T_tier_online_unchanged_B`（`Chan/Proofs/Fm10bExpandBranch.lean:621`） | `rfl` 失败：同上，在线版不再与 `firstOnlineBreakOrExpandS0?` 定义相等 | 改为 `unfold firstOnlineBreakOrExpand? firstOnlineBreakOrExpandS0?; congr 1; funext t; exact T_tier_unchanged_B (xs.take t) seed` |

补充核验（`logs/replace-trial-downstream-check.log`）：在替换副本中仅删除 `Chan/Proofs/InterfaceLaws.lean` 的两处多余 `List.length_map` 后，重新编译三个受牵连模块：
- `Chan.Proofs.InterfaceLaws`：通过（3.92s）
- `Chan.Proofs.CanonicalTowerExistence`：通过（1.45s）
- `Chan.Proofs.CanonicalTowerHistory`：通过（3.40s）

由此确认被跳过的 2 个下游模块本身没有任何失败定理。

### 5.3 语句锁差分（`FM-lock-v3`）

通过 `compute_lock_diff.py` 直接调用主干 `verification/auditor/Auditor/EnvGates.lean` 的 `FM.run "6a"` 与 `verification/runner/run.py:2463-2464` 相同的 JSON 规范编码与 sha256 算法，结果见 `logs/statement-lock-diff.log`：

1. 未改动主干基线复核（33 个锁定模块，3,424 条语句锁）：
   - `ACTUAL_ENTRIES=3424, FINDINGS=0, CHANGED=0, REMOVED=0, UNLISTED=0`（与 `formal_math/statement-lock.json` 逐条零差异）。
2. 替换试验副本差分（33 个锁定模块，3,424 条语句锁）：
   - `ACTUAL_ENTRIES=3424, FINDINGS=0, CHANGED=1, REMOVED=0, UNLISTED=0`
   - 唯一变更条目：
     - `Chan.Defs.Level.firstBreakOrExpand?`（`Chan.Defs.Level.CarryNine`）
       - 原哈希：`f6a7f17fa69f264527431f4baaee5768d24c9eaf8cf0c9017a27ffc2ec1b39df`
       - 新哈希：`fca0ce95df7ff10e71a4bdd8dfe0011c32eb23547e6e7d33969bc188da87ac44`
   - 未变更的关联条目说明：
     - `Chan.Defs.Level.firstOnlineBreakOrExpand?`（`a2b85754af9b103b8da166c4f806b1a75c5e47078c7efb1c5c5be88e7a1045d5`）：定义体仅按常量名引用 `firstBreakOrExpand?`，其自身表达式未变，故锁哈希不变。
     - `Chan.Defs.Level.firstBreakOrExpand?.match_1` 与 `firstBreakOrExpand?.match_3`：循环体内部模式匹配未变，故锁哈希不变。
     - `Chan.Defs.Level.completesUncapped`、`Chan.Defs.Level.noCapRule`、`Chan.Defs.Level.carryNineRule`：全部不变。

## 六、调用方

主干 `formal_math/` 中对 `firstBreakOrExpand?` 与 `firstOnlineBreakOrExpand?` 的全部直接与间接调用方普查如下。

### 6.1 定义层（`Chan/Defs/`）

| 声明 | 位置 | 调用关系 | 读取的返回值分量 | 收紧是否改变结果 | 证明依据 |
|---|---|---|---|---|---|
| `firstOnlineBreakOrExpand?` | `Chan/Defs/Level/CarryNine.lean:109` | 直接调用 `firstBreakOrExpand? (xs.take t) seed requireThird` | 完整 `Option (Nat × Bool)`（命中、块尾 `cutEnd`、扩展标志 `hasExp`） | 不变（全域逐点相等） | `firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?` |
| `completesUncapped` | `Chan/Defs/Level/NoCap.lean:17` | 直接调用 `firstOnlineBreakOrExpand? xs seed false` | 仅读是否命中与第一分量 `Prod.fst`（块尾 `cutEnd`，与 `some j` 比较）；忽略第二分量 `hasExp` | 不变（全域逐点相等） | `completesUncappedTight_eq` |
| `noCapRule` | `Chan/Defs/Level/NoCap.lean:25` | 间接调用：两字段 `rank` 与 `confirmed` 均只读 `completesUncapped xs i j` | 间接仅读命中与 `cutEnd` | 不变（`BlockRule` 严格相等） | `noCapRuleTight_rank_eq`、`noCapRuleTight_confirmed_eq`、`noCapRuleTight_eq_noCapRule` |
| `sameLevelRule` | `Chan/Defs/Level/SameLevel.lean:16` | 仅当 `subRule := noCapRule` 且 `k < atDepth` 时委托 `noCapRule`；其余分支不调用 | 委托时与 `noCapRule` 相同 | 不变（严格相等） | `sameLevelRule_noCapRuleTight_eq` |
| `carryNineRule`（及 `carryScore`、`carryClass`、`nineAt`、`earlyTimingPullback`、`atCarryCap`） | `Chan/Defs/Level/CarryNine.lean:115-186` | **不调用** `firstBreakOrExpand?` 与 `firstOnlineBreakOrExpand?`；其中途径二 `earlyTimingPullback` 直接调用 `z.departureIndex? .up xs <|> z.departureIndex? .down xs`，九段分支调 `nineAt`，单段脱核分支直接判 `¬ z.extendsWith leave`，三段成核分支直接判 `j == seed + 3` | 无 | 无关，恒不变 | 定义审查确认零引用；语句锁 `Chan.Defs.Level.carryNineRule` 哈希不变 |

### 6.2 证明层与测试层（`Chan/Proofs/`、`ChanTest/`）

| 模块 | 调用声明 | 调用目标与读取分量 | 收紧对结果（命题真值与陈述）的影响 |
|---|---|---|---|
| `Chan/Proofs/Fm10bExpandBranch.lean` | `firstBreakOrExpandB_eq_scanHitB` | `firstBreakOrExpand?`，完整 `Option (Nat × Bool)` | 陈述与真值不变；证明脚本需调整（见第五节） |
| `Chan/Proofs/Fm10bExpandBranch.lean` | `T_tier_unchanged_B`、`T_tier_online_unchanged_B` | `firstBreakOrExpand?` 与 `firstOnlineBreakOrExpand?`（`requireThird = true`），完整返回值 | 陈述与真值不变；证明脚本需调整（见第五节） |
| `Chan/Proofs/Fm10bExpandBranch.lean` | `prop4_B`、`prop5_B` | `firstOnlineBreakOrExpand?` 完整返回值；`firstBreakOrExpand?` 命中与 `r.1`（`cutEnd`） | 陈述、真值与原证明均不变（`prop5_B` 经 `firstBreakOrExpandB_eq_scanHitB` 衔接） |
| `Chan/Proofs/InterfaceLaws.lean` | `firstBreakOrExpand?_mapEmb`、`firstOnlineBreakOrExpand?_mapEmb`、`firstBreakOrExpand?_dual`、`firstOnlineBreakOrExpand?_dual`、`firstOnlineBreakOrExpand?_prefix`、`scan_bounds`（私有）、`nocap_*`、`sameLevel_nocap_interfaceLaws` | 前五条读完整返回值；`scan_bounds` 读命中与 `j`；`nocap_*` 经 `noCapRule` 间接读 `cutEnd` | 陈述与真值全不变；仅两处 `simp` 需删除未使用的 `List.length_map`（见第五节） |
| `Chan/Proofs/CanonicalTowerBase.lean` | `scan_minThree`（私有）、`nocap_det`、`nocap_minThree` | `scan_minThree` 读 `firstBreakOrExpand?` 命中与 `j`；后两条经 `noCapRule` 间接读 | 陈述、真值与原证明全不变（替换试验直接编译通过） |
| `Chan/Proofs/CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`ChanTest/Fm10bChoiceCases.lean` | 多条 `noCapRule` 与 `sameLevelRule d noCapRule` 定理及 `decide +kernel` 见证 | 全部经 `noCapRule` 间接调用 | 陈述、真值与原证明全不变（替换试验下游核验全部通过） |

## 七、每条定理的陈述原文

以下逐字抄录 `formal_math/ChanExplore/ScanTight2480.lean` 中的全部 26 条手写定理（16 条公开定理与 10 条私有引理；另编译器自动生成 23 条辅助证明项与匹配等式，合计 49 条 `.thmInfo`，全部经 `audit_axioms.lean` 核验并记录于 `logs/AXIOMS.log`，公理并集仅含 `[propext, Quot.sound]`）。

### 7.1 公开定理（16 条）

```lean
-- L249 (public)
theorem scanHitWith?_tight_eq (gate : Center P → Nat → Bool)
    (hgate : ∀ (z : Center P) (k : Nat), z.stop < k → gate z k = false)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitWithTight? gate xs seed req = scanHitWith? gate xs seed req

-- L283 (public)
theorem scanHitBTight?_eq_scanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitBTight? xs seed req = scanHitB? xs seed req

-- L288 (public)
theorem onlineScanHitBTight?_eq_onlineScanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitBTight? xs seed req = onlineScanHitB? xs seed req

-- L296 (public)
theorem firstBreakOrExpandTight?_eq_scanHitBTight? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandTight? xs seed req =
      (scanHitBTight? xs seed req).map (fun h => (h.cutEnd, h.hasExp))

-- L329 (public)
theorem firstBreakOrExpandTight?_eq_firstBreakOrExpand? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandTight? xs seed req = firstBreakOrExpand? xs seed req

-- L336 (public)
theorem firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandTight? xs seed req = firstOnlineBreakOrExpand? xs seed req

-- L345 (public)
theorem firstOnlineBreakOrExpand?_eq_onlineScanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? xs seed req =
      (onlineScanHitB? xs seed req).map (fun h => (h.cutEnd, h.hasExp))

-- L355 (public)
theorem firstOnlineBreakOrExpandTight?_eq_onlineScanHitBTight?
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandTight? xs seed req =
      (onlineScanHitBTight? xs seed req).map (fun h => (h.cutEnd, h.hasExp))

-- L364 (public)
theorem firstBreakOrExpandTightNoUpper?_eq_firstBreakOrExpand?
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandTightNoUpper? xs seed req = firstBreakOrExpand? xs seed req

-- L395 (public)
theorem scanHitATight?_eq_scanHitA? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitATight? xs seed req = scanHitA? xs seed req

-- L401 (public)
theorem scanHitS0_tight_ne :
    scanHitS0Tight? ceS0_P1P2 0 false = none ∧
    (∃ hit, scanHitS0? ceS0_P1P2 0 false = some hit ∧
      hit.branch = .viaExpand ∧ hit.z.stop = 3 ∧ hit.k = 6) ∧
    scanHitS0Tight? ceS0_P1P2 0 false ≠ scanHitS0? ceS0_P1P2 0 false

-- L424 (public)
theorem completesUncappedTight_eq (xs : List (Seg P)) (i j : Nat) :
    completesUncappedTight xs i j = completesUncapped xs i j

-- L434 (public)
theorem noCapRuleTight_rank_eq (d : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    noCapRuleTight.rank d xs past i j = noCapRule.rank d xs past i j

-- L441 (public)
theorem noCapRuleTight_confirmed_eq (d : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    noCapRuleTight.confirmed d xs past i j = noCapRule.confirmed d xs past i j

-- L446 (public)
theorem noCapRuleTight_eq_noCapRule : noCapRuleTight = noCapRule

-- L455 (public)
theorem sameLevelRule_noCapRuleTight_eq (d : Nat) :
    sameLevelRule d noCapRuleTight = sameLevelRule d noCapRule
```

### 7.2 私有引理（10 条）

```lean
-- L136 (private)
private theorem center_stop_ge_three (z : Center P) : 3 ≤ z.stop

-- L141 (private)
private theorem range_add_succ_aux (start n : Nat) :
    (List.range (n + 1)).map (start + ·) =
      start :: (List.range n).map (fun i => start + 1 + i)

-- L150 (private)
private theorem range_map_split_two {start len : Nat} (h : 2 ≤ len) :
    (List.range len).map (start + ·) =
      [start, start + 1] ++ (List.range (len - 2)).map (fun i => start + 2 + i)

-- L159 (private)
private theorem findSome?_append_none {α : Type u} {β : Type v}
    (l₁ l₂ : List α) (f : α → Option β) (h : ∀ x ∈ l₂, f x = none) :
    (l₁ ++ l₂).findSome? f = l₁.findSome? f

-- L176 (private)
private theorem findSome?_map_opt_local {α : Type u} {β : Type v} {γ : Type w}
    (l : List α) (g : α → Option β) (f : β → γ) :
    l.findSome? (fun x => (g x).map f) = (l.findSome? g).map f

-- L187 (private)
private theorem findSome?_congr_local {α : Type u} {β : Type v}
    (l : List α) (f g : α → Option β) (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g

-- L198 (private)
private theorem thirdAt_eq_false_of_gt_stop {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (hk : z.stop < k) : z.thirdAt d xs k = false

-- L209 (private)
private theorem scanStep_eq_none_of_gt_stop {gate : Center P → Nat → Bool}
    (hgate : ∀ (z : Center P) (k : Nat), z.stop < k → gate z k = false)
    {xs : List (Seg P)} {z : Center P} {req : Bool} {k : Nat} (hk : z.stop < k) :
    scanStep gate xs z req k = none

-- L228 (private)
private theorem gateB_eq_false_of_gt_stop (z : Center P) (k : Nat) (hk : z.stop < k) :
    gateB z k = false

-- L234 (private)
private theorem gateA_eq_false_of_gt_stop (z : Center P) (k : Nat) (hk : z.stop < k) :
    gateA z k = false
```

## 八、没做完或证不出的

本轮所有数学判定、全域等价定理、调用方恒等定理、独立副本替换编译试验及 `FM-lock-v3` 语句锁差分均已完成且全部经 Lean 4.36.0 内核检查通过，无证不出的项。

按任务边界，本步只做预研判定，不改主干、不开 PR，因此以下属于后续 `decl` PR 阶段的动作未在本步执行：
1. 未在正式分支提交 `CarryNine.lean` 改写、`InterfaceLaws.lean` 两处 `List.length_map` 清理、`Fm10bExpandBranch.lean` 三条定理的证明更新以及 `statement-lock.json` 更新；
2. 未运行完整七步 CI 门禁流水线（语句锁差分已复用主干 `Auditor/EnvGates.lean` 与 `run.py` 同款哈希逻辑在全部 33 个锁定模块上精确核算，基线校验 3,424/3,424 零差异）。

## 九、产物清单与 sha256、主干文件摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 9.1 主干文件摘要对比

- 固定提交：`405fb24662acd41e689149b9f3dd318ab6b2e6e9`
- 核对文件数：955（见 `baseline-before.sha256` 与 `baseline-after.sha256`，两者 sha256 均为 `6592a8e2851e14ea40d9cea2807f3a5cc64aec22768d6fd26f40c4538d19d32f`）
- 差异数：`DIFF_COUNT=0`（见 `logs/BASELINE_DIFF.log`），副本中全部 955 个主干文件与固定提交逐字节一致。

### 9.2 公理日志、卫生日志与构建日志位置

- 全量公理日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/AXIOMS.log`（`total_theorems=49 pub=16 priv=33 union_axioms=[propext, Quot.sound]`）
- 卫生扫描日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/HYGIENE.log`（`TOTAL_CODE_HITS=0`）
- 探索模块编译日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/build-explore.log`
- 替换试验补丁：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/replace-trial.patch`
- 替换试验全模块编译日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/replace-trial-build.log`
- 替换试验下游模块核验日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/replace-trial-downstream-check.log`
- 语句锁差分日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/statement-lock-diff.log`
- 主干基线比对日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/logs/BASELINE_DIFF.log`

### 9.3 产物清单与 sha256

完整清单（含 `REPORT.md` 自身哈希）亦见 `/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/artifacts.sha256`：

| 文件（相对 `/Volumes/AgentStorage/fm/tmp/fm-pre-2480-scan/`） | sha256 | 字节数 |
|---|---|---:|
| `audit_axioms.lean` | `a93c4d1ef7452ac50f03d5bebd3a246d147293cd1dbcc2d05b8c0b70fd6c9c44` | 2277 |
| `baseline-after.sha256` | `6592a8e2851e14ea40d9cea2807f3a5cc64aec22768d6fd26f40c4538d19d32f` | 134630 |
| `baseline-before.sha256` | `6592a8e2851e14ea40d9cea2807f3a5cc64aec22768d6fd26f40c4538d19d32f` | 134630 |
| `check_hygiene_and_baseline.py` | `b0b90292c08b7819615040079eb4c1420b5cd6f9d1491e88d2f8bb0ee41df013` | 4908 |
| `compute_lock_diff.py` | `faed966eda9ff30565fb4d28dc1095c7304f2892effa265b369c7780c31bfa0d` | 7410 |
| `formal_math/ChanExplore/ScanTight2480.lean` | `6d4bf800e18d2b4b919e5abce71e42db04f112257424bff91766f54c26ef4b12` | 20136 |
| `lean.sh` | `02d277b212c9a12e230b0a1fff72507420a05e65c862443cc5011acb3b2503fb` | 464 |
| `logs/AXIOMS.log` | `298295135c7fd39dff8fe0f6b06e7a36581d38db5291fec1a59ddb4020300a99` | 7187 |
| `logs/BASELINE_DIFF.log` | `b3e8fdd081a76d95b2af63406e91bab7127052e86b0aafdf47c7639a6099ed3a` | 37 |
| `logs/HYGIENE.log` | `1156364aabb5db1c1249879eed8e15aa92b55125a0d6d2f78abfd90b7367bf01` | 130 |
| `logs/build-explore.log` | `76397e8158d3c22ce500680ec13189b1c9982d32744094cbce694275b0b62b79` | 102 |
| `logs/replace-trial-build.log` | `c746ce75317cf28f81119bafdd1b57c4268528909a95ef6533b8fb5bbe55848a` | 12577 |
| `logs/replace-trial-downstream-check.log` | `c9c82352afa34bf86dc939383815a4ac1e86db7532d9c4a5a862111fef8ea667` | 135 |
| `logs/replace-trial.patch` | `ec41badd2382fe9b5e4a2d2f6f1e5952c66a255f82ab9bed3768ad98332471b4` | 698 |
| `logs/statement-lock-diff.log` | `2bca59257d35b86e31054849b3a33c6366bc20e24e7057ec1f27ea7500a3e3af` | 503 |
| `rebuild.py` | `5e0b6046a330b37c2473f349fb93ad4db10e043597c39c38f368b82c6d731f50` | 2404 |
| `run_replace_trial.py` | `11c68e216823f3c008df5398f371793bfbc2bb2b224c02f3affb41077f7308c6` | 5507 |

### 9.4 镜像同步

镜像分支：`wip/fm-pre-research-mirror`，目录：`pre-research/fm-pre-2480-scan/`。
同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2480-scan"`。
同步结果见下方推送后补记的本地归档回执与最终回复。

本地归档回执：镜像提交 SHA 为 `c6464430fe50fb5ae442f90996735b395e28c4a0`（分支 `wip/fm-pre-research-mirror`，目录 `pre-research/fm-pre-2480-scan/`）。该提交包含本报告正文、新增 Lean 探索模块、审计与替换试验脚本、主干 955 文件摘要清单与全部日志；本回执行在推送后补记。
