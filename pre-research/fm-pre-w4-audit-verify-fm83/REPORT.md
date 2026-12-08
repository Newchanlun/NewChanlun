# FM-83（#2629）审计线见证草稿非作者核验报告

总结论：`BLOCK`

核验对象：分支 `wip/fm-pre-research-mirror` 提交 `ca37593bd1d3633a744fb38c7d7f611dbc8131b8` 下 `pre-research/fm-pre-w4-audit-draft-fm83/draft/formal_math/` 的全部 7 份 Lean 草稿及同目录 `REPORT.md`（SHA-256 `8c841d438d45d9b43b57fafe8802ccee8db83ed30b5f5600ac4e145056b3aa28`）。
任务书：孤立分支 `pack/w4-audit` 提交 `5c836c5216b66148f60366e3143c8b34f6290512` 的 `VERIFY-FM-83.md`（实测 SHA-256 `71770fdb81b4181a45527b02d55a7df3ab0f21acc667d443bf2f4fa0bfc3e263`，与指定值一致）。
基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。
工作目录：OrbStack Linux `/var/tmp/fm-pre-w4-audit-verify-fm83/`（收尾已清理），共享主检出 `/Users/silencehan/Projects/NewChanlun` 与只读金源全程未写入。依赖按基线 `formal_math/verification/runner/README.md` 普通构建口径复制至 OrbStack 原生文件系统，未从源码编译 Mathlib，未运行七步闸门。

## 起始磁盘情况

Mac 宿主 `df -h`：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s5         926Gi   850Gi    31Gi    97%     16M  249M    6%   /System/Volumes/Data
/dev/disk7s1         931Gi   912Gi    19Gi    98%     12M  199M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   116Gi    80Gi    36Gi    69%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux `df -h /var/tmp`：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       117G   80G   37G  69% /
```

## 草稿文件 SHA-256 核对

全部 7 份草稿文件的实测 SHA-256 与起草报告完全一致（见 `logs/02_draft_sha256.log`）：

| 文件 | 实测 SHA-256 | 与起草报告一致 |
|---|---|---|
| `Chan/Audit/Math/Fm83NestLiteral.lean` | `f5469f3d980f93056cb7ea2b72a04711ee78a0a52ee1a7b7255f686fa887d978` | 是 |
| `Chan/Audit/Math/Fm83Return.lean` | `62cbae45701045042ab328c278f252bba28d7868faece6ddedd64ad82e9af51f` | 是 |
| `Chan/Audit/Separation/Fm83Consol.lean` | `ca04a4f83df26429b0dce9066952c731f08f81d5c4a6c15a342cea0ee8a83717` | 是 |
| `Chan/Audit/Separation/Fm83Nest.lean` | `ef39225dce26c42775f320cc024087502d20a3fd044ba79c8073dbbb4a450115` | 是 |
| `Chan/Audit/Separation/Fm83TrendKind.lean` | `658337b5424c3315340bfb31bc5ef0abdc00c7ae0832eb271b933abbb7f7e1bb` | 是 |
| `Chan/Audit/Separation/Fm83Turn.lean` | `6a29e630a728cb4b7e66394e148926ab221e6d48bf2959846e579972212dfa59` | 是 |
| `Chan/Audit/Separation/Fm83Windows.lean` | `acde9eb1059a0392bf56470185a7cf8ec591b7dc39151889f5d7eb0b424ffcda` | 是 |

## 逐文件结论汇总

| 文件 | 结论 | 公开定理数（含私有） | BLOCK 与 NOTES 摘要 |
|---|---|---|---|
| `Chan/Audit/Math/Fm83NestLiteral.lean` | `BLOCK` | 2（2） | BLOCK（第 1 条）：L181 未使用变量 `hk` 导致 `lake build --wfail` 编译失败；L22 至 L23 含局部 `set_option`，与 L181 一并修复后可零警告编过。 |
| `Chan/Audit/Math/Fm83Return.lean` | `PASS+NOTES` | 1（3） | NOTES：L91、L121、L136、L146、L150、L159、L172、L174、L177 文档串仍残留 `ChanTest.DynamicsCrossingWitnesses.*` 旧路径名，L167、L171 残留「见证 2」措辞；L8 至 L10、L15 有未用 Mathlib 导入。 |
| `Chan/Audit/Separation/Fm83Consol.lean` | `BLOCK` | 5（5） | BLOCK（第 1 条）：L22 至 L23 含局部 `set_option`，实测删除后 `lake build --wfail` 零警告通过（550ms）。 |
| `Chan/Audit/Separation/Fm83Nest.lean` | `BLOCK` | 1（1） | BLOCK（第 1 条）：L20 至 L21 含局部 `set_option`，实测删除后 `lake build --wfail` 零警告通过（650ms）。NOTES：L180 文档串写「保留原名」，定理实已改名为 `b20_mainAndStrictSeparate`。 |
| `Chan/Audit/Separation/Fm83TrendKind.lean` | `PASS+NOTES` | 1（1） | NOTES：L4 `import Mathlib.Tactic.IntervalCases` 未使用；本文件只分离主干代理 `TrendFormingProspect` 与 `classifyTrend`，不含力度与非背驰判据（与 B-22 留空策略一致）。 |
| `Chan/Audit/Separation/Fm83Turn.lean` | `BLOCK` | 6（6） | BLOCK（第 1 条）：L20 至 L21 含局部 `set_option`，实测删除后 `lake build --wfail` 零警告通过（1.5s）。 |
| `Chan/Audit/Separation/Fm83Windows.lean` | `BLOCK` | 3（3） | BLOCK（第 1 条）：L24 至 L25 含局部 `set_option`，实测删除后 `lake build --wfail` 零警告通过（1.2s）。 |

基线复核项：`Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`（B-23，附录第 4 条），`lake build --wfail Chan.Audit.Math.LiteralRefutations` 零警告通过（206ms），公理为 `[propext, Classical.choice, Quot.sound]`。

## 逐文件逐定理五条封闭核验表

说明：全部 7 份草稿均无 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`（见 `logs/04_static_checks.log`）；全部 19 条公开定理的 `#print axioms` 仅含标准公理（见 `logs/07_axioms_and_set_option.log`）；全部 7 份草稿均无博文课行号引文（第 4 条均记「无引文」）；第 5 条经脚本按基线源码规则实测直连与传递闭包均为零违规（见 `logs/08_verify_layering.log`）。

### 1. `Chan/Audit/Math/Fm83NestLiteral.lean`（结论：`BLOCK`）

- 对应条目：B-20 全称加强式、附录第七节第 2 条（字面全称读法）。
- 第 1 条（编译、公理、禁令）：**不通过（BLOCK）**。
  - 原件执行 `lake build --wfail Chan.Audit.Math.Fm83NestLiteral` 失败（见 `logs/06_build_all.log`）：`Chan/Audit/Math/Fm83NestLiteral.lean:181:10: warning: Variable name 'hk' is not explicitly referenced.`（基线 `lakefile.toml:8` 开启 `linter.unusedVariables = true`，起草方只用 `lake env lean` 传入 `autoImplicit`、`relaxedAutoImplicit`，漏测了 `linter.unusedVariables` 与 `--wfail`）。
  - L22 `set_option maxRecDepth 10000` 与 L23 `set_option maxHeartbeats 6000000` 属于多余局部选项。实测删除 L22 至 L23 并将 L181 `else if hk : k = 0 then analyseW1 k h` 改为 `else if k = 0 then analyseW1 k h` 后，`lake build --wfail Chan.Audit.Math.Fm83NestLiteral` 零警告通过（956ms，见 `logs/07_axioms_and_set_option.log`）。
  - 修改方案：删 L22 至 L23，并把 L181 的 `hk : ` 去掉。
  - 公理（去掉 `--wfail` 生成 `.olean` 后实测）：两条公开定理均只依赖 `[propext, Classical.choice, Quot.sound]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Math/` 符合 `precheck.py:36-37` 的 `audit` 角色；模块名合 `[A-Za-z][A-Za-z0-9_]*`（`precheck.py:53`）；命名空间 `Chan.Audit.Math.Fm83NestLiteral` 与现有 `Chan/Audit/Math/` 一致；导入 `Chan.Audit.Literal.DynamicsAndAudit`、`Chan.Audit.Separation.Fm83Turn`、`Mathlib.Tactic.FinCases` 全部满足 `Headers.lean:23-62` 与 `run.py:2733-2782` 的 `AUDIT_LANES` 规则（传递闭包 40 个模块零违规）；无全限定名或短名冲突。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `b20_marketTraceChecks`（L205） | B-20、附录第 2 条 | BLOCK（同文件 L181 警告与 L22 至 L23 `set_option`）；公理标准 | 是。在同一价格序列 `hW1` 与后缀 `tailW1` 上证明三层跨度 `[8,12]`、`[9,12]`、`[11,12]` 严格收缩围绕 `turnT = 12`，顶底两层 `DivSegment = true`，中层 `observedSpan = true`、`SmallDivTriggersBigTurn = true`、`TurnWithoutSameLevelDiv = true`，且 `StrictNestedDivChain = true`、`b20_validMultiLevelNestChain = true`、`b20_allLevelsHaveSameLevelDiv = false`。 | 是。三层帧 `topPre`、`middlePre`/`middleFull`、`frame0_hW1`/`frame0_fullW1` 均由 `hW1`/`fullW1` 经 `Seg.ofBounds` 构造，并完整证明 `Center`、`Finished`、`StageLedger` 与 `DivFrame` 全部合法性义务；`NestLevelRecord` 的两项布尔字段由主干 `DivOnline` 与 `TurnWithoutSameLevelDiv` 算出，无自由布尔。注：三层分析器为手构多级 `DivFrame`（非规范塔），中层 `middleFullSteps` 含连续两向上段（深度 1 允许）且观察跨度 `[9,12]` 与中层趋势比较窗 `[7,12]` 不同（起草报告观察 2 已照实说明）。 | 无引文 |
| `refute_b20_everyValidNestChainHasAllSameLevelDivProposal`（L218） | B-20、附录第 2 条 | BLOCK（同上）；公理标准 | 是。结论精确为 `¬ b20_everyValidNestChainHasAllSameLevelDivProposal`，直接否证锁定的 B-20 全称加强命题，未偷换陈述。 | 是。直接以上述经主干函数算出的 `chain` 与 `turnT = 12` 实例证否，未用自由布尔填 `NestLevelRecord`。 | 无引文 |

### 2. `Chan/Audit/Math/Fm83Return.lean`（结论：`PASS+NOTES`）

- 对应条目：B-17（趋势背驰后不必然越沿回拉的反模型）。
- 第 1 条（编译、公理、禁令）：通过。`lake build --wfail Chan.Audit.Math.Fm83Return` 零警告通过（1.1s），无局部 `set_option`，无禁令项；公理为 `[propext, Classical.choice, Quot.sound]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Math/` 符合 `precheck.py:36-37`；导入 `Chan.Proofs.DynamicsCrossing`、`Chan.Proofs.RealEndpoints`、`Chan.Defs.*` 及具体 `Mathlib.*` 子模块（无整库 `import Mathlib`），全部符合 `Headers.lean:23-62` 与 `run.py:2733-2782`（传递闭包 49 个模块零违规）；命名空间一致；无全限定名冲突（两个私有引理 `mem_observedFrom`、`mem_observedT` 与 `ChanTest.DynamicsCrossingWitnesses` 短名相同但处于不同命名空间且为 `private`）。
- NOTES：
  1. L91、L121、L136、L146、L150、L159、L172、L174、L177 共 9 处文档串把本地声明误写作 `ChanTest.DynamicsCrossingWitnesses.{obsT,anchorT,trendNoBudget,signalT}`，L167、L171 保留「见证 2」旧编号（纯文档串残留，未导入 `ChanTest`，建议入库前改成 `Chan.Audit.Math.Fm83Return.*`）。
  2. L8 至 L10、L15 导入的 `Mathlib.Algebra.Order.Archimedean.Basic`、`BigOperators` 及 `Mathlib.Tactic.Ring` 未在本文件使用，系从测试文件重述带入。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `mem_observedFrom`（L56，`private`） | 辅助引理 | 通过 | 是。证明 `rawSeg h i ∈ observedFrom h j`。 | 是。纯列表索引性质。 | 无引文 |
| `mem_observedT`（L127，`private`） | 辅助引理 | 通过 | 是。证明 `readerT 0 h` 的段表包含索引 `i ≥ 7` 的实测单步段。 | 是。基于 `readerT` 与 `bookT`。 | 无引文 |
| `b17_trendNeedNotReturn`（L180） | B-17 | 通过；公理标准 | 是。在同一无限路径 `priceT` 与 `trendNoBudget` 上，证明主干 `TrendDiv = true`、`DivOnline = true`、`LivenessHyp`、`InertiaHyp`、`PullbackHyp`、`LinearPullbackHyp`（`κ = 1, slack = 0`）、`signalT`、最近枢核配准全部成立，而 `¬ DivReturnsToCenterHyp trendNoBudget signalT`。如实仅反驳主干接口上的无预算普遍蕴含，未冒称解决早晚期强弱保证对照。 | 是。由显式 9 点前缀 `obsT = [1,4,2,3,8,5,7,6,10]` 与后续 9/8 交替无限路径 `priceT` 经 `Seg.ofBounds` 构造段表，完整证明 `Center`、`StageLedger`、`DivFrame` 全部合法性义务，并由主干 `TrendDiv`、`DivOnline` 与 `DivReturnsToCenterHyp` 判定。手构 `readerT`/`analyseT` 不冒称规范塔（L20 至 L21 已明记）。 | 无引文 |

### 3. `Chan/Audit/Separation/Fm83Consol.lean`（结论：`BLOCK`）

- 对应条目：B-15、B-16、附录第七节第 1 条、B-17（跳穿核与落核分离）。
- 第 1 条（编译、公理、禁令）：**不通过（BLOCK）**。
  - 原件 `lake build --wfail Chan.Audit.Separation.Fm83Consol` 虽能编过，但 L22 `set_option maxRecDepth 10000` 与 L23 `set_option maxHeartbeats 4000000` 违反本任务书第 1 条「审计线文件一律不留局部 `set_option`」规则。
  - 实测删除 L22 至 L23 后，`lake build --wfail Chan.Audit.Separation.Fm83Consol` 零警告通过（550ms，见 `logs/07_axioms_and_set_option.log`）。
  - 修改方案：删除 L22 与 L23。
  - 全部 5 条定理公理均为 `[propext, Classical.choice, Quot.sound]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Separation/` 符合 `precheck.py:36-37`；导入 `Chan.Defs.Dynamics.Divergence`、`Chan.Proofs.RealEndpoints`、`Chan.Defs.Dynamics.StructImpulse`、`Mathlib.Tactic.FinCases` 均合规（`Headers.lean:23-62`，`run.py:2733-2782`，传递闭包 39 个模块零违规）；命名空间一致，无重名冲突。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `b15_singleCenterConsolNotTrend`（L128） | B-15 | BLOCK（删 L22 至 L23）；公理标准 | 是。在同一单枢前缀 `w13aH`、同一帧 `w13aAFrame`、同一力度窗 `spec` 与 `.strict` 模式下，证明 `sameScope.length = 1`、`ConsolDiv = true` 且 `TrendDiv = false`，精确分离单枢盘整背驰与趋势背驰。 | 是。由有理数价格序列 `w13aH = [0,10,6,9,7,11]` 经 `Seg.ofBounds` 构造段表，完整证明 `Center`、`StageLedger` 与 `DivFrame` 全部合法性义务，经主干 `ConsolDiv`、`TrendDiv` 算出。手构单帧分析器不冒称规范塔（L11 至 L12 已明记）。 | 无引文 |
| `b16_samePrefixDifferentConfirmation`（L141） | B-16 | BLOCK（同上）；公理标准 | 是。同一前缀 `w13aH` 上 `DivOnline = true`；追加 `[8]` 落核且未创新高得 `DivConfirmed = true`；追加 `[12,8]` 先刷新高点得 `DivConfirmed = false`；追加 `[10]` 未刷新亦未越沿得 `DivConfirmed = false`。精确分离前瞻在线信号与事后确认。 | 是。全部由真实价格前缀 `w13aH` 与真实价格后缀经主干 `DivOnline`、`DivConfirmed`、`DivGeometry.touches` 算出，未使用 `DivergenceObs` 自由布尔。 | 无引文 |
| `b16_postHocCannotBePrefixSignal`（L149） | B-16、附录第 1 条 | BLOCK（同上）；公理标准 | 是。对任意仅看前缀的函数 `signal : List ℚ → Bool`，证明 `signal w13aH` 不能同时等于 `postHoc [8]` 与 `postHoc [12, 8]`，表明事后确认不可实现为纯前缀信号。 | 是。依赖上述真实价格前缀与后缀经主干 `DivConfirmed` 算出的两个不同真值。 | 无引文 |
| `b16_confirmationUsesOwnReturnGuard`（L157） | B-16、附录第 1 条 | BLOCK（同上）；公理标准 | 是。对 `w13aH` 上任意后缀 `tail`，证明若 `postHoc tail = true`，则 `tail.any (fun p => !ahead .up p (edge .up z13a.core)) = true`，直接呈现 `DivConfirmed` 在自身定义中已内置返回越沿检验（从它推回拉即取回前提）。 | 是。直接展开主干 `DivConfirmed` 与 `w13aAFrame` 的实测边界及核 `z13a`，无自由布尔。 | 无引文 |
| `b17_crossingNeedNotTouch`（L172） | B-17 | BLOCK（同上）；公理标准 | 是。同一前缀 `w13aH`（核 `[7,9]`）追加 `[5]`（从 11 直接跳穿到 5），`DivConfirmed`（即 `DivCrossedCore`）为真而 `DivTouchedCore` 为假，精确分离越沿确认与离散落核确认。 | 是。由真实价格前缀 `w13aH` 与后缀 `[5]` 经主干 `DivConfirmed`、`DivTouchedCore` 算出。 | 无引文 |

### 4. `Chan/Audit/Separation/Fm83Nest.lean`（结论：`BLOCK`）

- 对应条目：B-20（主链与严格链分离）、附录第七节第 2 条（主干双档读法）。
- 第 1 条（编译、公理、禁令）：**不通过（BLOCK）**。
  - L20 `set_option maxRecDepth 10000` 与 L21 `set_option maxHeartbeats 4000000` 多余。实测删除 L20 至 L21 后，`lake build --wfail Chan.Audit.Separation.Fm83Nest` 零警告通过（650ms，见 `logs/07_axioms_and_set_option.log`）。
  - 修改方案：删除 L20 与 L21。
  - 公理为 `[propext, Classical.choice, Quot.sound]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Separation/` 符合 `precheck.py:36-37`；导入 `Chan.Defs.Dynamics.Divergence`、`Chan.Proofs.RealEndpoints`、`Mathlib.Tactic.FinCases` 均合规（传递闭包 38 个模块零违规）；命名空间一致，无重名冲突。
- NOTES：L180 文档串写「历史见证 W17a（对撞盘点组，保留原名）」，而本文件实际已更名为 `b20_mainAndStrictSeparate`，措辞略滞后。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `b20_mainAndStrictSeparate`（L181） | B-20、附录第 2 条 | BLOCK（删 L20 至 L21）；公理标准 | 是。在同一价格序列 `crossingH` 与同一链 `[(2, topSpan), (0, topSpan)]` 上，验证下层不可观察时 `NestedDivChain = false`；换为可观察下层 `validLower` 后，主链 `NestedDivChain = true` 而严格链 `StrictNestedDivChain = false`。精确呈现下层可观察性及主干双档分离。 | 是。输入由 `crossingH = [0,2,0,2,10,12,10,12,10,15]` 经 `Seg.ofBounds` 构造，完整证明 `Center`、`StageLedger` 与 `DivFrame` 全部合法性义务，经主干 `DivSegment`、`observedSpan`、`NestedDivChain`、`StrictNestedDivChain` 算出。注：手构双层帧（非规范塔），且 `crossinglegs` 沿用基线 W17a 在索引 4 与 5 间留一空步（符合 `DivFrame.chronological`）。 | 无引文 |

### 5. `Chan/Audit/Separation/Fm83TrendKind.lean`（结论：`PASS+NOTES`）

- 对应条目：B-22（主干形成前景代理与完成趋势分类的分离）。
- 第 1 条（编译、公理、禁令）：通过。`lake build --wfail Chan.Audit.Separation.Fm83TrendKind` 零警告通过（434ms），无局部 `set_option`，无禁令项；公理仅为 `[propext]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Separation/` 符合 `precheck.py:36-37`；导入 `Chan.Defs.Level.TrendType` 与 `Mathlib.Tactic.IntervalCases` 均合规（传递闭包 16 个模块零违规）；命名空间一致，无重名冲突。
- NOTES：
  1. L4 `import Mathlib.Tactic.IntervalCases` 在本文件未使用，建议清理。
  2. 如起草报告已如实说明，本定理分离的是主干无力度代理 `TrendFormingProspect` 与完成分类 `classifyTrend`，不证明带非背驰条件的字面命题 `Chan.Audit.Literal.b22_formingAndCompletedSeparated`。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `b22_formingAndFinishedSeparate`（L43） | B-22 | 通过；公理 `[propext]` | 是（按起草报告所限定的主干阶段分离口径）。在同一 8 段表 `steps` 上，第 6 段边界的 `earlyBlock` 满足 `TrendFormingProspect = true` 而 `classifyTrend = some .consolidation`；第 8 段边界的 `lateBlock` 满足 `classifyTrend = some .uptrend` 而 `TrendFormingProspect = false`。未偷换成字面存在命题。 | 是。由显式 8 段交替表 `steps`（经 `Seg.ofBounds` 构造）经主干 `Center.window?` 取中枢，完整证明两个 `Finished` 块全部合法性义务（含 `accounted`），再由主干 `TrendFormingProspect` 与 `classifyTrend` 算出，未使用 `UpTrendCandidate` 自由布尔。 | 无引文 |

### 6. `Chan/Audit/Separation/Fm83Turn.lean`（结论：`BLOCK`）

- 对应条目：B-18（附录第七节第 3 条终结三分不穷尽）、B-21（小转大两种语境与无本级背驰转折）。
- 第 1 条（编译、公理、禁令）：**不通过（BLOCK）**。
  - L20 `set_option maxRecDepth 8000` 与 L21 `set_option maxHeartbeats 3000000` 多余。实测删除 L20 至 L21 后，`lake build --wfail Chan.Audit.Separation.Fm83Turn` 零警告通过（1.5s，见 `logs/07_axioms_and_set_option.log`）。
  - 修改方案：删除 L20 与 L21。
  - 全部 6 条定理公理均为 `[propext, Classical.choice, Quot.sound]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Separation/` 符合 `precheck.py:36-37`；导入 `Chan.Defs.Dynamics.Divergence`、`Chan.Proofs.RealEndpoints` 合规（传递闭包 37 个模块零违规）；命名空间一致，无全限定名冲突（`wit_C3_*` 三条与 `ChanTest.Fm2556Replay2479Witnesses` 同短名，分属不同命名空间）。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `wit_C3_smallDiv_not_implies_reverseThird`（L288） | B-21 | BLOCK（删 L20 至 L21）；公理标准 | 是。在 W1 双层分析器上证明 `SmallDivTriggersBigTurn = true` 而 `trendEndClassify ... .reverseThird = false`，并核验四帧均非 `none`。注：此处向 `trendEndClassify` 传 `specW1`（而非 `bigSpecW1`）不影响 `.reverseThird` 支判定（`b18_finishedTurnWithoutThreeLabels` 与 `b21_smallTriggerWithoutBigDivergence` 已用 `bigSpecW1` 同样证得 `.reverseThird = false`）。 | 是。由真实价格序列 `hW1`、`tailW1` 经 `Seg.ofBounds` 构造双层段表，完整证明 `Center`、`Finished`、`StageLedger`（采用核验 `CanSeedCenter` 的 `anySeededRule`）与 `DivFrame` 全部合法性义务。手构双层帧不冒称规范塔（起草报告已明记）。 | 无引文 |
| `wit_C3_smallDiv_and_reverseThird_both_true`（L450） | B-21 | BLOCK（同上）；公理标准 | 是。在 W3 双层分析器上证明 `SmallDivTriggersBigTurn = true` 与 `trendEndClassify ... .reverseThird = true` 同时成立，证二者相交。 | 是。同上，由 `hW3`、`tailW3` 经 `Seg.ofBounds` 构造，完整证明全部 `Center`、`Finished`、`StageLedger`、`DivFrame` 合法性义务。 | 无引文 |
| `wit_C3_reverseThird_not_implies_smallDiv`（L475） | B-21 | BLOCK（同上）；公理标准 | 是。在 W2 双层分析器上证明 `trendEndClassify ... .reverseThird = true`，而对任意 `small` 与 `turn`，`SmallDivTriggersBigTurn = false`，并核验底层两帧非 `none`。 | 是。由 W3 复用段表并将底层前缀帧改为 `opened := none`（合法 `DivFrame`），经主干函数判定。手构双层帧不冒称规范塔。 | 无引文 |
| `b18_finishedTurnWithoutThreeLabels`（L497） | B-18、附录第 3 条 | BLOCK（同上）；公理标准 | 是。在 W1 上证明大级相邻完成块 `finA_W1`（上涨）与 `finB_W1`（盘整）在 `stop = first` 衔接、`oldTrend? ... 12` 非空、大级真实比较窗 `trendWindow?` 匹配 `bigSpecW1.window`、`TrendDiv = false`，且 `trendEndClassify` 的三个标签 `.divergentExit`、`.internalReversal`、`.reverseThird` 全为 `false`。确凿证明现行三分不穷尽，且非空分析器或错配窗导致的伪假。 | 是。使用同一 W1 真实行情、`anySeededRule`、已证 `Finished`/`StageLedger`/`DivFrame` 与主干 `trendWindow?` 匹配窗，无自由布尔。 | 无引文 |
| `b21_smallTriggerWithoutBigDivergence`（L512） | B-21 | BLOCK（同上）；公理标准 | 是。在同一 W1 构造上证明 `SmallDivTriggersBigTurn = true`、`TurnWithoutSameLevelDiv = true` 且 `trendEndClassify ... bigSpecW1 ... .reverseThird = false`。注：`TurnWithoutSameLevelDiv` 内部用分解实际窗口覆盖 `spec.window`（`Divergence.lean:550-553`），故传入 `specW1` 与 `bigSpecW1` 完全等价。 | 是。由 W1 双层合法帧经主干 `SmallDivTriggersBigTurn`、`TurnWithoutSameLevelDiv`、`trendEndClassify` 算出。 | 无引文 |
| `b21_bigTurnWithoutSmallTrigger`（L524） | B-21 | BLOCK（同上）；公理标准 | 是。在 W1 行情与大级完成块不变、仅关闭底层前缀帧待定段 `opened := none` 的 `analyseW1WithoutSmall` 上，证明底层 `DivOnline = false`、`SmallDivTriggersBigTurn ... 0 1 0 12 = false`，而大级 `TurnWithoutSameLevelDiv = true`。 | 是。由 `analyseW1WithoutSmall`（所有 `DivFrame` 已证合法）经主干函数算出，手构双层帧不冒称规范塔。 | 无引文 |

### 7. `Chan/Audit/Separation/Fm83Windows.lean`（结论：`BLOCK`）

- 对应条目：B-19（同一行情两种合法分解改变比较窗与背驰判定）、B-18（独立离开背驰终结与无独立离开的直接反向三类终结）。
- 第 1 条（编译、公理、禁令）：**不通过（BLOCK）**。
  - L24 `set_option maxRecDepth 10000` 与 L25 `set_option maxHeartbeats 4000000` 多余。实测删除 L24 至 L25 后，`lake build --wfail Chan.Audit.Separation.Fm83Windows` 零警告通过（1.2s，见 `logs/07_axioms_and_set_option.log`）。
  - 修改方案：删除 L24 与 L25。
  - 全部 3 条定理公理均为 `[propext, Classical.choice, Quot.sound]`。
- 第 5 条（分层与落点）：通过。落点 `Chan/Audit/Separation/` 符合 `precheck.py:36-37`；导入 `Chan.Audit.Separation.Fm83Consol`、`Chan.Audit.Separation.Fm83Turn`、`Mathlib.Tactic.FinCases`、`Mathlib.Tactic.IntervalCases` 均合规（传递闭包 42 个模块零违规）；命名空间一致，无重名冲突。

| 定理 | 对应条目 | 第 1 条 | 第 2 条（是否说明所称分离或否定） | 第 3 条（输入溯源与合法性） | 第 4 条（引文） |
|---|---|---|---|---|---|
| `b19_twoLegalDecompositions`（L97） | B-19 | BLOCK（删 L24 至 L25）；公理标准 | 是。在同一价格序列 `history`、同一段表 `steps`、同一块规则 `anySeededRule` 下，两个合法完成块 `finished false` 与 `finished true` 均分类为 `.uptrend`，仅因第一枢是否纳入触核桥段使 `trendWindowOfDecomp?` 选出不同前窗 `[3,5]` 与 `[4,5]`，同一后窗 `[8,9]` 与同一力度配方 `recipe` 下 `divJudge` 由 `true` 变为 `false`。精确对应 B-19。 | 是。由 `history = [0,2,0,2,8,10,12,10,12,19]` 经 `Seg.ofBounds` 构造 9 段表，`Center.window?` 取中枢，两分解均完整证明 `Finished` 与 `StageLedger`（`anySeededRule`），且 `frame` 已证全部 9 段的 `DivFrame.observed`。手构分解不冒称规范塔同时选中两种分法（起草报告已明记）。 | 无引文 |
| `b18_independentDivergentExit`（L150） | B-18 | BLOCK（同上）；公理标准 | 是。在 `history` 与追加 `[11]` 上证明 `lastCenter` 末坐标为 8、独立离开窗 `c = [8,9]`、`TrendDiv = true` 且 `trendEndClassify ... .divergentExit = true`。精确见证存在独立 `c` 段的趋势背驰终结支。 | 是。复用已证合法的 `stage false` 构成 `frame` 与 `frameExtended`（全部 `DivFrame` 义务已证），经主干 `TrendDiv`、`trendEndClassify` 算出。 | 无引文 |
| `b18_directReversalWithoutIndependentExit`（L349） | B-18 | BLOCK（同上）；公理标准 | 是。在 W16 构造上证明 `classifyTrend w16Finished = some .uptrend`、`w16Finished.stop = z16E.stop`（末枢覆盖结束处切断、无独立 `c`）、`TrendDiv = false` 且 `trendEndClassify ... .reverseThird = true`。精确见证无独立 `c` 时由反向三类点终结的路径。 | 是。由 `w16PH`/`w16EH` 经 `Seg.ofBounds` 构造段表，完整证明 `Center`、`Finished`（含 `accounted` 检验 `CanSeedCenter`）、`StageLedger` 与 `DivFrame`。注：`w16EStage` 沿用 #2322 W16 的恒真块规则 `witnessRule`，其块内成核覆盖约束由 `w16Finished.accounted` 单独保证。 | 无引文 |

## 对起草报告「不适用」「未决」理由与台账建议的核对

逐组核对 `formal_math/formalization.yaml`（B-15 至 B-23）与起草报告：

1. **B-15（建议合入后改为 `已分离`）**：**成立**（前提是先清除 `Fm83Consol.lean` 的第 1 条 BLOCK 并入库）。`formalization.yaml` 无字面声明债，`b15_singleCenterConsolNotTrend` 已在同帧同窗分离 `ConsolDiv` 与 `TrendDiv`，结合既有 `ChanTest.Closeout2322Regressions.w13` / `w13_combined` 覆盖入枢与再离两窗，证据够得上 `已分离`。
2. **B-16（建议合入后改为 `已分离`，将 `DivergenceObs` 两条声明明记为标签级）**：**基本成立，带一条台账同步提示**（前提是先清除 `Fm83Consol.lean` 的第 1 条 BLOCK 并入库）。`Fm83Consol` 的三条 B-16 定理已在真实价格前缀与后缀上用主干 `DivOnline`、`DivConfirmed` 彻底完成了前瞻信号与事后确认的分离及循环性呈现，避免了 #2598 第 3 项否决的 `DivergenceObs` 自由布尔写法。提示：`formalization.yaml` 当前 B-16 的 `exact_proposition` 末尾仍写「待下游 Chan/Audit/Math 证成对应 043:30 的分离见证 b16_exAnteAndExPostSeparated」，后续 `decl` 登记 PR 把 `audit_status` 改为 `已分离` 时，须同步说明已用主干行情见证替代 `DivergenceObs` 标签壳，以免台账正文与状态脱节。
3. **B-17（判为部分起草、未决，建议保留 `null`）**：**完全成立**。`formalization.yaml` 中 B-17 的核心命题是早期强保证（024:16/029:16/052:22 必然逆转/扩展/反趋势）与晚期弱保证（098:16 回拉最后中枢）的收窄分离。`Fm83Return.b17_trendNeedNotReturn` 证伪的是「主干背驰加活性/惯性/回复无预算蕴含越沿回拉」，`Fm83Consol.b17_crossingNeedNotTouch` 分离的是「越沿与落核」，两者都不比较早晚期强弱保证；主干目前亦无绑定塔与完成块的强保证后继接口。起草工位拒绝以越沿反模型冒充 `已分离` 或 `已否证`、坚持暂留 `null` 并给出不依赖自由布尔的 `decl` 签名建议，处置严谨正确。
4. **B-18（建议合入后改为 `已分离`）**：**成立**（前提是先清除 `Fm83Windows.lean` 与 `Fm83Turn.lean` 的第 1 条 BLOCK 并入库）。三条见证分别覆盖 `.divergentExit`（独立 `c`）、`.reverseThird`（无独立 `c` 直接反转）与三标签全假完成转折（附录第 3 条），与 `formalization.yaml` 的范围限定一致。
5. **B-19（建议合入后改为 `已分离`）**：**成立**（前提是先清除 `Fm83Windows.lean` 的第 1 条 BLOCK 并入库）。`b19_twoLegalDecompositions` 直接在同一价格表与段表上给出两种合法完成块导致前窗与 `divJudge` 翻转的机检见证，精准命中 B-19。
6. **B-20（对两种读法各给证书；建议合入后改为 `已分离`，同时单列全称已否证）**：**处置成立**（前提是先清除 `Fm83Nest.lean` 与 `Fm83NestLiteral.lean` 的第 1 条 BLOCK 并入库）。起草工位同时交付了主干 `NestedDivChain` 对 `StrictNestedDivChain` 的分离证书（`Fm83Nest.b20_mainAndStrictSeparate`）以及锁定全称加强式 `b20_everyValidNestChainHasAllSameLevelDivProposal` 的行情驱动证伪证书（`Fm83NestLiteral.b20_marketTraceChecks` 与 `refute_b20_everyValidNestChainHasAllSameLevelDivProposal`），稳妥覆盖了附录第七节第 2 条的两种可能读法，无需在未获裁定前押注单边。
7. **B-21（建议合入后改为 `已分离`，限帧接口、同源规范两层塔另核）**：**成立**（前提是先清除 `Fm83Turn.lean` 的第 1 条 BLOCK 并入库）。五条定理在双层合法帧上完整给出 `SmallDivTriggersBigTurn` 与 `.reverseThird` 的相交及互不蕴含，并补充了 `SmallDivTriggersBigTurn` 与 `TurnWithoutSameLevelDiv` 的独立对照，边界限定与 `formalization.yaml` B-21 完全吻合。
8. **B-22（判为主干分离已起草、字面存在命题仍未决，优先保留 `null`）**：**完全成立**。`formalization.yaml` B-22 明文列出了 `UpTrendCandidate` 与 `b22_formingAndCompletedSeparated`，其中 107:30,32 的形成条件明确包含「非背驰类向上」，而主干 `TrendFormingProspect` 不读力度也不判背驰；同时 `UpTrendCandidate` 属于 #2598 第 3 项点名的自由布尔记录，不能用空壳记录应付。起草工位诚实界定 `Fm83TrendKind.b22_formingAndFinishedSeparate` 仅为主干无力度代理的阶段分离，优先保留 `null` 直到字面硬义务拆分或补齐带力度接口，处置完全合理。
9. **B-23（已有，建议保留 `已否证`）**：**成立**。基线 `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral` 经实测通过，保留现值无误。

附录第七节四条核对：
- 第 1 条（事后确认循环性呈现）：语义证据充分（`Fm83Consol` 两定理），待解除第 1 条 `set_option` BLOCK。
- 第 2 条（区间套字面档与主档分离）：双读法均有扎实证书（`Fm83Nest` 与 `Fm83NestLiteral`），待解除第 1 条 BLOCK（`set_option` 及 `Fm83NestLiteral.lean:181` 警告）。
- 第 3 条（终结三分不穷尽见证）：语义证据充分（`Fm83Turn.b18_finishedTurnWithoutThreeLabels`），待解除第 1 条 `set_option` BLOCK。
- 第 4 条（B-23 证书入库）：主干已有且实测通过。

## 观察

1. **漏检根因**：起草报告观察 3 记录草稿仅以 `lake env lean` 手动传 `autoImplicit=false`、`relaxedAutoImplicit=false` 逐文件检查，未走 `lake build --wfail`，因此漏掉了 `lakefile.toml:8` 开启的 `linter.unusedVariables = true`，导致 `Fm83NestLiteral.lean:181` 的未使用变量 `hk` 在真实 `lake build --wfail` 中直接报错。
2. **局部 `set_option` 普遍多余**：5 份带 `set_option maxRecDepth` / `maxHeartbeats` 的草稿全部可以在默认限制下 0.5s 至 1.5s 内零警告编过，属于从早期测试文件带入的惯性残留。全部删去后无任何定理需要放宽限额。
3. **B-20 正向存在性补充空间**：`Fm83NestLiteral` 证伪了全称加强式 `b20_everyValidNestChainHasAllSameLevelDivProposal`，并在文档串注明未否定存在逐层背驰的链，但尚未另写一条基于主干函数算出的 `b20_existsAllDivNestChainForTurn` 正向非空见证；这不构成 `BLOCK`（主干双档分离与全称证伪均已成立），仅作后续润色参考。
4. **文档串与规则行号细节**：
   - `Fm83Return.lean` 有 9 处文档串指向 `ChanTest.DynamicsCrossingWitnesses.*` 而非本模块，虽不影响编译与导入分层，建议与本轮 BLOCK 修复一并清理。
   - 起草报告第 41 行把 `precheck.py` 的 `audit` 路径记作第 34 至 37 行，实测基线 `precheck.py` 中第 33 至 35 行是 `proof`，`audit` 准确位于第 36 至 37 行。
5. **修复量小且全部明确**：本批草稿在数学语义、主干输入溯源、引文纪律、模块分层与未决/台账边界判断上质量很高；5 份文件的 `BLOCK` 全部落在第 1 条机械项上（删 5 处共 10 行局部 `set_option` + 去掉 `Fm83NestLiteral.lean:181` 的未用绑定 `hk :`），改动极小且可直接复验通过。
