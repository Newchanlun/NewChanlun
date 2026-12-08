# FM-82（#2628）审计线见证草稿的非作者核验报告

## 总结论

BLOCK

全票 7 份草稿文件（共 19 条 `theorem`）中：1 份 `PASS`，5 份 `PASS+NOTES`，1 份 `BLOCK`。

唯一阻断项为 `Chan/Audit/Separation/Fm82Oscillation.lean` 第 22 行含 `set_option maxRecDepth 32768`，违反封闭核验清单第 1 条关于禁止局部 `set_option` 的要求；实测删去该行后以 `lake env lean -D warningAsError=true` 仍零告警通过编译，说明该选项并非编译所需。其余 6 份文件及全部 19 条定理均在基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 上以 `lake build --wfail` 零告警编译通过，公理均限定于 `propext`、`Quot.sound`、`Classical.choice` 之内，未发现语义偷换、自由布尔顶替或分层违规。

## 核验对象与开工环境

- 任务书：分支 `pack/w4-audit` 提交 `f5a33b2cef32bfa272459f2ffc0e361245f66835` 的 `VERIFY-FM-82.md`，实测 SHA-256 为 `14950cc44f103893362276b61f669e875421a4766926ed94f35ac0ac6d242fa1`（与要求一致）。
- 草稿来源：分支 `wip/fm-pre-research-mirror` 提交 `f166def29868cd2c2c5ff03d04868f6b3bfb1ec8` 的 `pre-research/fm-pre-w4-audit-draft-fm82/`（含 `REPORT.md` 与 `draft/formal_math/` 下 7 个 Lean 文件，经目录递归核查无额外遗漏文件）。
- 编译基线：主干提交 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`（无 blob 稀疏浅检出至 OrbStack Linux `/var/tmp/fm-pre-w4-audit-verify-fm82/repo`）。
- 依赖与工具链：经 `scripts/fm_env.sh` 解析 OrbStack 已安装的 `Lean 4.36.0`；因开工时 `/var/tmp` 所在 Btrfs 盘仅余约 3 至 9 GiB，为避免写满宿主机盘，将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `cp -a` 独占复制到 Orb 原生 `tmpfs` 路径 `/tmp/fm-pre-w4-audit-verify-fm82/packages`（保留只读权限，防止 Lake 改写金源或重编 Mathlib），并核验 `realpath .lake/packages` 与 `realpath .lake/packages/mathlib` 均落于该独占副本目录。未改写共享主检出 `/Users/silencehan/Projects/NewChanlun`，未运行七步闸门。

开工时宿主机 macOS `df -h`：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    24Gi    40%    459k  249M    0%   /
devfs                210Ki   210Ki     0Bi   100%     725     0  100%   /dev
/dev/disk3s6         926Gi    11Gi    24Gi    31%      11  249M    0%   /System/Volumes/VM
/dev/disk3s2         926Gi    15Gi    24Gi    29%    1.8k  249M    0%   /System/Volumes/Preboot
/dev/disk3s4         926Gi   932Mi    24Gi     4%     507  249M    0%   /System/Volumes/Update
/dev/disk1s2         500Mi   6.0Mi   483Mi     2%       1  4.9M    0%   /System/Volumes/xarts
/dev/disk1s1         500Mi   5.6Mi   483Mi     2%      38  4.9M    0%   /System/Volumes/iSCPreboot
/dev/disk1s3         500Mi   596Ki   483Mi     1%      60  4.9M    0%   /System/Volumes/Hardware
/dev/disk3s5         926Gi   858Gi    24Gi    98%     16M  249M    6%   /System/Volumes/Data
map auto_home          0Bi     0Bi     0Bi   100%       0     0     -   /System/Volumes/Data/home
/dev/disk7s1         931Gi   912Gi    19Gi    98%     12M  201M    6%   /Volumes/AgentStorage
/dev/disk2s1         5.0Gi   2.4Gi   2.6Gi    48%      64   28M    0%   /System/Volumes/Update/SFR/mnt1
/dev/disk5s1         520Mi   421Mi    96Mi    82%    2.0k  982k    0%   /Volumes/DuoPlus 1.0.25-arm64
/dev/disk3s1         926Gi    15Gi    24Gi    29%    459k  249M    0%   /System/Volumes/Update/mnt1
OrbStack:/OrbStack   115Gi    93Gi    23Gi    81%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux `df -h`（开工时）：`/`（`/dev/vdb1`，Btrfs）116G 已用 93G 可用 23G（核验期间受并行任务影响一度降至 1.4G），`/tmp`（tmpfs）13G 已用 0 可用 13G。

## 文件 SHA-256 核对

全部 7 份草稿文件与起草报告 `REPORT.md` 所列指纹逐字一致（详见 `logs/sha256_check.log`）：

| 草稿相对路径（`formal_math/` 下） | 实测 SHA-256 | 与起草报告一致 |
| --- | --- | --- |
| `Chan/Audit/Cases/Fm82BottomThirdSell.lean` | `fa8a41ef71b62903866e38f33c93999c135d85842cc267448869cee07faf4ff5` | 是 |
| `Chan/Audit/Cases/Fm82Lesson54.lean` | `cff98fbc582c5512a202766f9effd7e4b8d2e6510de12181d3f3f3135b09df10` | 是 |
| `Chan/Audit/Math/Fm82ThirdPointRefutation.lean` | `01ded19048c3eb9927a8f35dcae4beed2f39c7234037a1b7c9469b191b4000f2` | 是 |
| `Chan/Audit/Separation/Fm82Oscillation.lean` | `da6ab09c315af12da5362134da568b2ff6eb436258a9bdf7ddc0052bb67e998a` | 是 |
| `Chan/Audit/Separation/Fm82SecondBuy.lean` | `96d3c14d18ecee477e255dd99a40f9f32fe11e576ef1286dc543243f52ffac12` | 是 |
| `Chan/Audit/Separation/Fm82ThirdPoints.lean` | `2c32b41bf2ccab4970a7c7cab677f86cf8b647531e1fcc9f062fcb83e39efa29` | 是 |
| `Chan/Audit/Separation/Fm82WeakSafety.lean` | `f5254e8e90da55054151be07238e03a70ea1149f9fb8e2d65431f1db1d95c149` | 是 |

## 逐文件结论汇总

| 文件 | 定理数 | 结论 | 核心说明 |
| --- | ---: | --- | --- |
| `Chan/Audit/Separation/Fm82ThirdPoints.lean` | 6 | `PASS+NOTES` | 编译、公理、语义、分层全过；备注 `openStage`/`oneStage` 为手构分解而非规范塔提取，部分输入按数学需要不交替或不共端（文档串已如实说明） |
| `Chan/Audit/Math/Fm82ThirdPointRefutation.lean` | 1 | `PASS` | 直接否证 `B4Claim.{0}`，显式证明 `Alternating fixedSteps`，五项全过 |
| `Chan/Audit/Cases/Fm82Lesson54.lean` | 2 | `PASS+NOTES` | 覆盖附录第 1 条反事实与触边对照；备注 `oneStage` 为手构分解，`Chan/Audit/Cases/` 为基线首次启用的合规范目录 |
| `Chan/Audit/Separation/Fm82SecondBuy.lean` | 2 | `PASS+NOTES` | 真实 `divJudge`、`isFirstBuy` 与 `secondStrength?` 分离 V1 与 V4；备注 `turnStage` 使用局部自定义 `sampleRule` 手构分解（文档串已说明非规范塔），`completedPairPrices?` 未内置阶段门（定理体已另行断言 `phaseAt = some .transition`） |
| `Chan/Audit/Separation/Fm82WeakSafety.lean` | 3 | `PASS+NOTES` | 同一真实一买路径上成枢期限内平价可出而严格获利失败；备注沿用局部 `sampleRule` 手构分解、买点后第 7 与第 8 段同为向下（深度 1 允许但不交替）、未封装 `StageReader` 直接代入 `WeakSafetySpec`（范围已在报告如实限定） |
| `Chan/Audit/Separation/Fm82Oscillation.lean` | 1 | `BLOCK` | 清单第 1 条不通过：第 22 行含 `set_option maxRecDepth 32768`（违反禁写局部 `set_option` 规则）；删去该行即可零告警编译通过。其余第 2 至 5 条全过且为全批唯一规范塔深度 1 提取见证 |
| `Chan/Audit/Cases/Fm82BottomThirdSell.lean` | 4 | `PASS+NOTES` | 同时完成 B-14 附录第 6 条主干判例与旧字面陈述 `b14_bottomThirdSellSeparatesFromTrendBreak` 的实算证明；备注旧新两视角为手构分解且末枢分别覆盖 `[4, 8)` 与 `[4, 7)`（文档串与报告已如实说明） |

## 逐文件逐定理核验表（五项封闭清单）

日志依据：`logs/build_and_axioms.log`、`logs/test_no_setopt.log`、`logs/layering_and_names.log`。

### 1. `Chan/Audit/Separation/Fm82ThirdPoints.lean`（结论：`PASS+NOTES`）

- 对应条目：B-11 固定首对、附录第 2 条、附录第 3 条、附录第 4 条。
- 第 1 条（编译、公理、禁词）：通过。`lake build --wfail Chan.Audit.Separation.Fm82ThirdPoints` 成功；无禁词，无 `set_option`。
- 第 4 条（引文）：无引文。
- 第 5 条（模块分层与落点）：通过。落点 `Chan/Audit/Separation/` 属于 `formal_math/verification/precheck/precheck.py:36-37` 的 `ROLES[b"audit"]`；模块名与命名空间 `Chan.Audit.Separation.Fm82ThirdPoints` 严格一致，首行 `module` 且带 `@[expose] public section`（满足 `Auditor/Headers.lean:37-38` 与 `Auditor/EnvGates.lean:274-278`）；导入 `Chan.Audit.Separation.CenterChoice`、`Chan.Defs.Level.NoCap`、`Chan.Defs.Signal.Points`，均属 `formal_math/verification/runner/run.py:2734-2735,2740-2748,2774-2775` 允许的 `FOUNDATION | AUDIT_LANES`，未导入 `ChanTest`；与基线全部声明零重名。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `firstShapeDoesNotFallThrough` | `[propext]` | 是。同枢同段表上同时证明位置 `stop - 1 = 2` 与位置 `stop = 3` 的 `thirdShapeAt .down` 均为真、首个纯形态位置为 `2`、`2` 不过时序门而 `3` 过时序门，但两处 `thirdAt` 均为假且 `departureIndex? = none`，精确刻画附录第 2 条「首个位置不顶替」。 | 由价格折线 `[9, 5, 8, 1, 2, 3]` 经 `legs` 生成段表，中枢由主干 `Center.window? earlySteps 0 3` 算出，无自由布尔或手填中间结构。末两段同为 `.up`（不交替），此为两处连续位置同时满足 `thirdShapeAt .down` 的数学必要条件，文档串第 65 行已如实写明。 |
| `templateAndGeometry` | `[propext, Quot.sound]` | 是。同一核 `[4, 8]`、同一段表 `templateStage.steps`、同一端价 `templateStage.prices?` 与同一切点 `6` 上，正式 `thirdGeometry` 为真，而以核为区间的 `BreakoutRetest` 四种 `(allowGapLeave, useExitEndpoint)` 开关组合全为假，精确刻画附录第 3 条。 | 由严格交替共端折线 `[1, 8, 4, 9, 3, 10, 9]` 经 `legs` 与主干 `Center.window? templateSteps 0 5` 算出；`templateStage` 为手构 `oneStage` 分解（非规范塔提取），其 `StageLedger` 全部证明义务由内核检查通过，文档串第 10 行已说明。 |
| `fixedPairSeparates` | `[propext]` | 是。同一五段输入与同一中枢位置 `3` 上，`fixedCenter.thirdAt .up fixedSteps 3 = true` 而 `fixedFirstPairThirdControl fixedCenter .up fixedSteps 3 = false`，精确刻画 B-11 固定首对分离。 | 由五段交替不共端段表 `fixedSteps`（经 `leg` 构造）与主干 `Center.window? fixedSteps 0 3` 算出，无自由字段。不共端为否证仅设 `Alternating` 的 `B4Claim` 所必需。 |
| `destroyedButEntryOutside` | `[propext, Quot.sound]` | 是。同一输入切点 `5` 上，`missedEntryCenter.destroyed` 与 `thirdAt .up 3` 为真，而 `thirdGeometry`、`thirdPoint`、`isThirdBuy` 为假，覆盖附录第 4 条缺起价门分支。 | 由五段不共端段表 `missedEntrySteps` 与主干 `Center.window?` 算出，`missedEntryStage` 为手构 `oneStage` 分解（`StageLedger` 全部字段已证，非规范塔提取）。第 3 段起价 `0` 落在前序凸包 `[2, 3]` 之外在数学上需要不共端段。 |
| `destroyedButNotListed` | `[propext, Quot.sound]` | 是。同一输入切点 `5` 上，`goodCenter.destroyed` 与 `thirdAt .up 3` 为真，而未登枢账本 `unlistedStage` 的 `recent` 为空、`thirdPoint` 与 `isThirdBuy` 为假，覆盖附录第 4 条缺入账门分支。 | 由交替共端折线 `[2, 0, 1, 0, 3, 2]` 与主干 `Center.window?` 算出；`unlistedStage` 为手构 `openStage` 空枢账本（`StageLedger` 字段已证，非规范塔提取）。 |
| `destroyedButOnlyPseudo` | `[propext, Quot.sound]` | 是。同一输入切点 `5` 上，`goodCenter.destroyed`、`thirdAt .up 3` 与 `thirdPoint` 均为真，但深度 0 下 `isThirdBuy = false` 且 `isPseudoThirdBuy = true`，覆盖附录第 4 条缺层深门分支。 | 同 `goodSteps` 与 `goodCenter`；`baseStage` 为深度 0 手构 `oneStage` 分解（`StageLedger` 字段已证，非规范塔提取）。 |

### 2. `Chan/Audit/Math/Fm82ThirdPointRefutation.lean`（结论：`PASS`）

- 对应条目：B-11（`B4Claim.{0}` 全称否证）。
- 第 1 条（编译、公理、禁词）：通过。`lake build --wfail Chan.Audit.Math.Fm82ThirdPointRefutation` 成功；无禁词，无 `set_option`。
- 第 4 条（引文）：无引文。
- 第 5 条（模块分层与落点）：通过。落点 `Chan/Audit/Math/` 属于 `precheck.py:36-37` 的 `audit` 角色许可范围；仅导入 `Chan.Audit.Separation.Fm82ThirdPoints`（`run.py:2774-2775` 允许 `Chan.Audit` 内部互导）；命名空间、文件头与暴露段合规范，与基线零重名。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `refuteFixedPairUnderAlternating` | `[propext, Classical.choice, Quot.sound]` | 是。直接证明 `¬ Chan.Audit.Separation.CenterChoice.B4Claim.{0}`，否定「仅在 `Alternating` 前提下固定首对读法全域等于 `Center.thirdAt`」的全称命题。 | 复用 `Fm82ThirdPoints.fixedSteps` 与 `fixedCenter`（主干 `Center.window?` 算出），并在定理内由 `List.IsChain` 显式证明 `Alternating fixedSteps`，无自由字段。 |

### 3. `Chan/Audit/Cases/Fm82Lesson54.lean`（结论：`PASS+NOTES`）

- 对应条目：B-11 附录第 1 条（`054:24` 四段反事实审计记录）。
- 第 1 条（编译、公理、禁词）：通过。`lake build --wfail Chan.Audit.Cases.Fm82Lesson54` 成功；无禁词，无 `set_option`。
- 第 4 条（引文）：Lean 文件内无课行号引文（标题仅写「第 54 课」）。起草报告第 40 行援引 `docs/chanlun/text/blog/054-第54课.md:24`，经回查博文正本确认：第 12 行为作者题署「作者：缠中说禅(2007-05-24 01:37:31)」，第 76 行为正文界线「---------↑正文---------」，第 24 行处于界内、无行首注、无行内注，末句逐字为「当然，如果前面d1>g2，那g2就是第三类卖点了。」，完全准确。
- 第 5 条（模块分层与落点）：通过。`Chan/Audit/Cases/` 在基线原本为空目录（尚未建文件），但在 `precheck.py:37` 已显式列入 `ROLES[b"audit"]`，`run.py:2743` 将其归入 `Chan.Audit` 道，`lakefile.toml:16-18` 的 `globs = ["Chan.*"]` 自动纳入构建。仅导入 `Chan.Audit.Separation.Fm82ThirdPoints`，合乎 `run.py:2774-2775`；文件头、暴露段、命名空间与重名检查全通过。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `counterfactualFourLegSell` | `[propext, Quot.sound]` | 是。四段折线 `19, 12, 16, 6, 10`（`d1 = 12 > g2 = 10`）上，证明中枢核为 `[12, 16]`、第 4 段 `6→10` 使 `thirdShapeAt .down 2 = true` 且 `firstShapeIndex? = some 2`，但正式 `thirdAt .down 2 = false`、`isThirdSell = false`、`isPseudoThirdSell = false`，精确刻画附录第 1 条「四段形态成立而正式判否」。 | 由交替共端折线 `[19, 12, 16, 6, 10]` 经 `legs` 与主干 `Center.window?` 算出；`counterStage` 与 `counterBase` 为手构 `oneStage` 分解（`StageLedger` 全部字段经内核核验，非规范塔提取），文档串第 8 行已明言非原图复算。 |
| `equalBoundaryStillOscillates` | `[propext, Quot.sound]` | 是。仅将末价改为 `12`（`d1 = g2 = 12`）作原文相触对照，证明 `thirdShapeAt` 与 `thirdAt` 均为假且切点 4 的 `phaseAt` 仍为 `.oscillation`。 | 同上，由交替共端折线 `[19, 12, 16, 6, 12]` 与主干 `Center.window?` 算出，`touchStage` 为手构 `oneStage` 分解。 |

### 4. `Chan/Audit/Separation/Fm82SecondBuy.lean`（结论：`PASS+NOTES`）

- 对应条目：B-10、附录第 5 条（二买版本一与版本四的分离）。
- 第 1 条（编译、公理、禁词）：通过。`lake build --wfail Chan.Audit.Separation.Fm82SecondBuy` 成功；无禁词，无 `set_option`。
- 第 4 条（引文）：无引文。
- 第 5 条（模块分层与落点）：通过。落点 `Chan/Audit/Separation/` 合乎 `precheck.py:37`；导入 `Chan.Audit.Separation.Fm82ThirdPoints` 与 `Chan.Defs.Dynamics.Divergence` 合乎 `run.py:2774-2775`；文件头、暴露段、命名空间与重名检查全通过。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `v4WeakButV1Rejects` | `[propext, Classical.choice, Quot.sound]` | 是。同一底背驰并回试破低的折线 `.lowerRetest` 上，证出已完成下跌趋势、连接窗与离开窗严格端点差分别为 `10` 与 `5`、主干 `divJudge` 与 `isFirstBuy` 在切点 8 为真、切点 10 仍在中阴且主干版本四 `secondStrength?` 报 `some .weak`（即 `isSecondBuy = true`），同时由独立读取器 `completedPairPrices?` 读出 `(14, 17, 13)` 使版本四位置条件 `positionOfPrices` 为真而版本一不破低条件 `noBreakOfPrices` 为假。 | 价格折线经 `legs`、主干 `Center.window?`、主干 `divJudge amplitude .strict` 与主干 `isFirstBuy` 算出，无自由布尔或手填价格。备注：`turnStage` 为手构深度 1 分解，采用文件内自定义的局部规则 `sampleRule`（非现役主干 `BlockRule` 与规范塔提取），其 `StageLedger` 与 `Finished`（含 `legal`、`actual`、`accounted`）全部证明义务已通过内核核验，且文档串第 10 行明确声明「不声称它来自规范塔」。另备注：`completedPairPrices?` 未内置 `phaseAt d cut = some .transition` 检查，但本定理第 140 与 141 行已显式验证阶段门与主干 `secondStrength?`。 |
| `bothPassWhenLowHolds` | `[propext, Classical.choice, Quot.sound]` | 是。对照样本 `.higherRetest` 仅把末价从 `13` 改为 `15`（不破一买低价 `14`），证出同一套主干函数与读取器下版本四报 `some .intermediate`，且 `positionOfPrices` 与 `noBreakOfPrices` 同为真，排除谓词恒假。 | 同上。 |

### 5. `Chan/Audit/Separation/Fm82WeakSafety.lean`（结论：`PASS+NOTES`）

- 对应条目：B-12（买卖点的保证，区分弱结构平价退出后件与严格获利保证）。
- 第 1 条（编译、公理、禁词）：通过。`lake build --wfail Chan.Audit.Separation.Fm82WeakSafety` 成功；无禁词，无 `set_option`。
- 第 4 条（引文）：无引文。
- 第 5 条（模块分层与落点）：通过。落点 `Chan/Audit/Separation/` 合乎 `precheck.py:37`；导入 `Chan.Audit.Separation.Fm82SecondBuy` 与 `Chan.Defs.Limits.Liveness` 合乎 `run.py:2774-2775`；文件头、暴露段、命名空间与重名检查全通过。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `firstBuyAndBreakEvenByFormation` | `[propext, Classical.choice, Quot.sound]` | 是（在起草报告明确限定的单路径口径内）。同一路径 `exitPath` 在时刻 8 对应前缀上满足主干 `isFirstBuy = true`（买价 14），在时刻 11 对应前缀上经 `Center.window?` 形成同深度中枢 `[12, 14]` 并入账 `formedStage.ledger.centers`，时刻 10（`8 < 10 ≤ 11`）恰好平价 `14 = exitPath 8`（满足 `WeakSafetySpec` 期限内不低于买价的后件），而时刻 11 价格仅为 `11`。 | 价格前缀经 `legs`、`Center.window?`、`divJudge` 与 `isFirstBuy` 算出。备注三点：其一，`formedStage` 沿用局部 `sampleRule` 手构分解（`StageLedger` 全部字段已证，非规范塔提取）；其二，`steps .equalExit` 在买点处第 7 段（`19→14`）与第 8 段（`14→12`）连续同为 `.down`（深度 1 `Decomposition` 类型允许，但不具备交替性）；其三，本文件未构造 `StageReader` 直接实例化全路径规格 `WeakSafetySpec`，起草报告第 63 行已如实限定范围。 |
| `noStrictProfitByFormation` | `[propext, Quot.sound]` | 是。证明在成枢期限内全部后续时刻 `[9, 10, 11]` 上均不存在严格高于买价 `14` 的价格。 | 复用同一 `exitPath`。 |
| `noStrictProfitEvenWithoutDeadline` | `[propext, Quot.sound]` | 是。在成枢后常值 `11` 的延拓 `exitPath` 上，对任意将来时刻 `t > 8` 证明不存在严格获利，分离平价退出与无期限严格盈利。 | 复用同一 `exitPath`（常值后缀构造透明，文档串第 59 行已写明）。 |

### 6. `Chan/Audit/Separation/Fm82Oscillation.lean`（结论：`BLOCK`）

- 对应条目：B-13（三类完备却有第四种，震荡买点不被一二三类与类三信号覆盖）。
- 第 1 条（编译、公理、禁词）：**BLOCK**。`lake build --wfail Chan.Audit.Separation.Fm82Oscillation` 虽然通过且公理合规范，但文件第 22 行写有 `set_option maxRecDepth 32768`，直接违反封闭核验清单第 1 条关于文件内不得出现局部 `set_option` 的要求（尽管七步闸门 `Auditor/Shape.lean:72-73` 白名单允许 `maxRecDepth`，但本清单明确禁止局部 `set_option`，且基线现有 `Chan/Audit/` 全部文件均无 `set_option`）。经在临时副本中删除第 22 行实测，`lake env lean -D warningAsError=true` 退出码 0 且零告警（见 `logs/test_no_setopt.log`），证明该选项纯属多余。**修改方式**：删除 `Chan/Audit/Separation/Fm82Oscillation.lean` 第 22 行 `set_option maxRecDepth 32768` 后重新编译核验即可通过。
- 第 4 条（引文）：无引文。
- 第 5 条（模块分层与落点）：通过。落点 `Chan/Audit/Separation/` 合乎 `precheck.py:37`；导入 `Chan.Audit.Separation.Fm82SecondBuy`、`Chan.Defs.Level.SameLevel`、`Chan.Defs.Level.Canonical` 合乎 `run.py:2774-2775`；文件头、暴露段、命名空间与重名检查全通过。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `oscillationWithoutAnyClass` | `[propext, Classical.choice, Quot.sound]` | 是。在规范塔深度 1 提取出的同一分解 `stage`、同一主干力度 `strength` 与同一切点 `4` 上，证出 `phaseAt = some .oscillation`、在线震荡买 `isOscillationBuy = true` 且确认震荡买 `isConfirmedOscillationBuy = true`，同时一、二、三类买卖六项与类三买卖两项共 8 个信号谓词全部为 `false`。 | 全批最高标准输入：16 价 15 段严格交替共端折线构 `AltSeq`；采用主干现役规则 `sameLevelRule 0 noCapRule` 构造 `LevelTower`，定理内显式证明 `ValidDecomp tower = true` 与 `IsCanonical tower = true`；经主干 `Decomposition.ofTowerStage?` 提取深度 1 分解；中枢由 `Center.window?` 算出，力度用主干 `divJudge`，`StageLedger` 全部义务由内核检查通过。 |

### 7. `Chan/Audit/Cases/Fm82BottomThirdSell.lean`（结论：`PASS+NOTES`）

- 对应条目：B-14、附录第 6 条（底部第三类卖点在同一时间窗口内与破底续跌的语义分离），及旧字面存在陈述 `Chan.Audit.Literal.b14_bottomThirdSellSeparatesFromTrendBreak`。
- 第 1 条（编译、公理、禁词）：通过。`lake build --wfail Chan.Audit.Cases.Fm82BottomThirdSell` 成功；无禁词，无 `set_option`。
- 第 4 条（引文）：无引文。
- 第 5 条（模块分层与落点）：通过。落点 `Chan/Audit/Cases/` 合乎 `precheck.py:37`；导入 `Chan.Audit.Separation.Fm82SecondBuy` 与 `Chan.Audit.Literal.SignalsAndLevels` 合乎 `run.py:2774-2775`；文件头、暴露段、命名空间与重名检查全通过。

| 定理名 | 公理 | 第 2 条：说明的是否即所称分离或否定 | 第 3 条：输入来源与合法性核查 |
| --- | --- | --- | --- |
| `thirdSellThenNonBreakingSecondBuy` | `[propext, Classical.choice, Quot.sound]` | 是。同一段表（`oldView.steps = newView.steps`）与同一中枢核 `[18, 19]` 上，证出新视角切点 8 主干真实一买为真、旧视角切点 9 结构破坏 `thirdAt` 与几何 `thirdGeometry` 及正式 `isThirdSell` 均为真、新视角切点 10 报次强二买（`isSecondBuy = true`），且紧随三卖的一段（第 9 段 `17→15`）全段低点 `15 > 14`，主干单枢续势前瞻 `TrendFormingProspect` 为假。精确对应 B-14 与附录第 6 条。 | 复用 `.higherRetest` 价格折线、主干 `Center.window?`、主干 `divJudge` 与 `isFirstBuy`。备注：`oldView`（`oneStage`，末枢覆盖 `[4, 8)` 含离开段）与 `newView`（`turnStage`，局部 `sampleRule`，末枢覆盖 `[4, 7)`）均为手构深度 1 分解（`StageLedger` 全部字段已证，非规范塔提取），文档串第 9 至 10 行与报告第 80 行已如实写明旧新视角差异。 |
| `integerProjectionExact` | `[propext, Classical.choice, Quot.sound]` | 是。核验投影到旧字面结构 `BottomThirdSellScenario` 的 5 个有理数价格原本即是整数 `18, 19, 14, 17, 15`，确保 `.floor` 投影无舍入失真。 | 5 个价格全部直接取自已算的 `oldCenter.core` 与 `newView.steps[7..9]`。 |
| `computedScenarioSeparates` | `[propext, Classical.choice, Quot.sound]` | 是。在实算投影出的 `computedScenario` 上证明 `b14_pureStructuralThirdSellLiteral` 与 `b14_nextLegFormsNonBreakingSecondBuy` 为真，而 `b14_nextLegBreaksPriorLow` 为假。 | 5 个整数价格由上述已算段与核投影，布尔字段 `hasBottomDivergence` 直接取主干 `isFirstBuy newView (judge .higherRetest) 8`，零自由布尔、零手填数值。 |
| `literalSeparationFromHistory` | `[propext, Classical.choice, Quot.sound]` | 是。直接证明受锁旧字面陈述 `Chan.Audit.Literal.b14_bottomThirdSellSeparatesFromTrendBreak`。 | 见证即 `computedScenario` 与 `computedScenarioSeparates`，完全由历史经主干函数算出。 |

## 对起草报告「不适用」「未决」处置与台账建议的核对

### 1. 「性质上不适用」条目

起草报告未将 B-10 至 B-14 或附录第 1 至 6 条中的任何一项判为「性质上不适用」，全部给出了具体 Lean 见证。经对照 `formalization.yaml` 与票面 #2628，该处置恰当。

### 2. B-10 旧字面存在陈述记为「未决」并建议以结构分离替代的核对

起草报告将 `Chan.Audit.Literal.b10_v1AndV4Separated` 记为「未决」，理由为载体 `SecondBuyCandidate` 含有与两臂无关的 `isFemaleFirstKiss : Bool`，主干无均线语境读取接口，故不以自由布尔或常量填充；并建议要么由冻结者改用主干见证作为验收指针，要么经 `decl` 评审追加无均线字段的 `B10StructuralPair` 与读取器 `b10StructuralPair?`。

**核对结论：该处置理由成立，方向稳妥。** 具体核查依据如下：

1. 源码核实：`formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:91-102` 确将 `isFemaleFirstKiss : Bool` 作为 `SecondBuyCandidate` 的必填字段；全仓检索 `formal_math/Chan/Defs/` 确认主干目前没有任何均线或「女上位第一吻」定义（零命中）。
2. 纪律对齐：票 #2628 做法第 2 步与 #2598 第 3 项明令禁止用自由布尔顶替本应由主干算出的字段，且 #2598 第 3 项明确点名 `SecondBuyCandidate`。与 B-14 的 `BottomThirdSellScenario` 不同（其唯一布尔字段 `hasBottomDivergence` 可由主干 `isFirstBuy` 算出），`SecondBuyCandidate.isFemaleFirstKiss` 无法从主干算出，直接实例化 `∃ c : SecondBuyCandidate` 必然填入一个未算出的常量布尔。不越权修改受锁声明、保持现状交 `decl` 裁决，符合分层纪律。
3. 需补充的一点技术事实（供下游决策参考）：经核对 `SignalsAndLevels.lean:128-132` 与 `:146-149`，`b10_secondBuyNoBreakCriterion` 与 `b10_secondBuyV4PositionDef` 实际上均未读取 `c.isFemaleFirstKiss` 字段（该字段对 `b10_v1AndV4Separated` 的真值在逻辑上无关）。因此起草方采取的是「即使字段未参与判据也不向字面载体填入未算布尔」的从严口径，该口径完全站得住脚；同时如果下游 `decl` 决定采纳其提议的新载体 `B10StructuralPair`，建议在 `b10StructuralPair?` 中同步对齐主干 `secondStrength?` 的阶段门（`phaseAt d cut = some .transition`）。

### 3. 各组 `audit_status` 建议值核对

| 组号 | 当前台账值 | 目标值 | 起草建议 | 非作者核对结论 |
| --- | --- | --- | --- | --- |
| B-10 | `null` | `已分离` | 暂保持 `null`；若冻结接受改指针或 `decl` 追加结构载体后再改 `已分离` | 建议成立。`formalization.yaml:736` 现行 `exact_proposition` 仍明确指向未决的 `b10_v1AndV4Separated`，在 `decl` 调整前保持 `null` 严谨且不抢跑。 |
| B-11 | `null` | `已分离` | 审计文件落地后改 `已分离` | 证据够得上。固定首对分离、`¬ B4Claim.{0}` 与附录第 1 至 4 条全部到位。 |
| B-12 | `null` | `已分离` | 审计文件落地后改 `已分离` | 证据够得上。结合既有 W23（期限接口对比）与 `Fm82WeakSafety`（同路径真实一买平价可出而无严格盈利），足以支撑 B-12 分离登记，但须保留单路径与非规范塔的范围限定。 |
| B-13 | `null` | `已分离` | 审计文件落地后改 `已分离` | 数学证据充分够得上（规范塔深度 1 提取、在线与确认震荡买真而 8 项其余信号全假），**但须先解决 `Fm82Oscillation.lean` 第 22 行 `set_option` 的 BLOCK 并重验通过后方可按此登记**。 |
| B-14 | `null` | `已分离` | 审计文件落地后改 `已分离` | 证据够得上。主干判例与旧字面存在陈述的实算证明双双到位，直接兑现 `formalization.yaml:1030`。 |

## 观察

1. `Fm82Oscillation.lean:22` 的 `set_option maxRecDepth 32768` 很可能是沿用 `ChanTest/Fm2555*` 模板带入的残留行；删去后编译依然仅耗时不到 1 秒且无告警，修复成本极低，建议起草方删除后重交核验。
2. 除 `Fm82Oscillation.lean` 采用现役主干规则 `sameLevelRule 0 noCapRule` 与通过 `ValidDecomp`/`IsCanonical` 的规范塔外，其余涉及 `Decomposition` 的 5 份文件（`Fm82ThirdPoints`、`Fm82Lesson54`、`Fm82SecondBuy`、`Fm82WeakSafety`、`Fm82BottomThirdSell`）均使用手构分解（其中后三份借助了局部 `sampleRule` 认证 `Finished`）。这些文件全部在 Lean 源码中通过了 `StageLedger` 与 `Finished` 的类型级合法性核验，且在文档串与起草报告中如实声明未走规范塔提取，未冒称规范塔产物，满足当前审计线见证要求；记录在案供后续需要塔级可达性时参考。
3. 核验过程严格使用独立只读金源副本（Orb 原生 `tmpfs`）和独立稀疏浅检出，收尾后已清理 OrbStack 中本任务自建的两个临时目录 `/var/tmp/fm-pre-w4-audit-verify-fm82/` 与 `/tmp/fm-pre-w4-audit-verify-fm82/`，未改动共享主检出、金源或任何业务分支与 issue。
