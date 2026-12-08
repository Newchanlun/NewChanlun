# FM-84（#2630）审计线见证的非作者核验报告

总结论：**PASS+NOTES**

## 1. 核验对象与完整性核对

* 仓库：`Newchanlun/NewChanlun`，对应议题：#2630（FM-84，清单 B 的 B-24 至 B-40 及计划附录第七节 4 项）。
* 任务书：`pack/w4-audit` 提交 `5c836c5216b66148f60366e3143c8b34f6290512` 的 `VERIFY-FM-84.md`，实测 SHA-256 为 `307efe6da5a454fafdeb8de82794cff8e3f28894cad7ff4186a9493452aef927`，与任务要求一致。
* 基线：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`（OrbStack Linux `/var/tmp/fm-pre-w4-audit-verify-fm84/repo` 稀疏浅检出 `formal_math`、`scripts`、`docs/chanlun/text/blog`）。
* 草稿：分支 `wip/fm-pre-research-mirror` 提交 `c16c5d9a2cd661aeec3c69fe44473f65f0206f37` 下 `pre-research/fm-pre-w4-audit-draft-fm84/` 的全部 7 个 Lean 文件及同目录 `REPORT.md`（SHA-256 `09439c6577caa9821cf10c87a6eebc83784f2e5792f22b0b1b1c72291069e857`）。经递归列举 `draft/formal_math/` 确认仅有下列 7 个 Lean 文件，SHA-256 与起草报告表逐字一致（详见 `logs/draft-sha256.log`）：

| 相对路径（`draft/formal_math/` 下） | 实测 SHA-256 | 与起草报告一致 | 单文件结论 |
|---|---|---|---|
| `Chan/Audit/Math/Fm84B31.lean` | `45ff87f13a8e4f6eb163fc411e3cb57c794742845350a8c4df37c7b3edf7d6a0` | 是 | PASS+NOTES |
| `Chan/Audit/Math/Fm84B37.lean` | `24f24cd75b1c422356e6582bcc1f3f7619bd76f2f65b507fde97d1767661ce92` | 是 | PASS+NOTES |
| `Chan/Audit/Math/Fm84EmptyTower.lean` | `48c6977f35b6fc802d5ffc6b4cd6e2d19d542ab32b3dce8a7bf920bf2df5123a` | 是 | PASS |
| `Chan/Audit/Math/Fm84M14.lean` | `38219b7a4d041cd6596edfe2303d0f3615ad9d3a75c995382070d4c53964f8a3` | 是 | PASS |
| `Chan/Audit/Separation/Fm84BasesAndRules.lean` | `40ecc9c2cd0baac82caef045c326aa140b370aaea494672888824a1f76fe0ad4` | 是 | PASS |
| `Chan/Audit/Separation/Fm84Pending.lean` | `db84a691bce88d5e97fc9e0357f435b03a8213c2f434c479a05a5f62089eea3a` | 是 | PASS+NOTES |
| `Chan/Audit/Separation/Fm84TiedCuts.lean` | `f4d1f974bcf15bcee7099c8495ae7f41c109e501614aae0335ea20ed86aa3b6e` | 是 | PASS+NOTES |

## 2. 环境与磁盘快照

* 开工磁盘（`df -h`）：Mac 主卷 `/System/Volumes/Data` 余 `32Gi`（总 `926Gi`），外置盘 `/Volumes/AgentStorage` 余 `19Gi`（总 `931Gi`），OrbStack Linux `/var/tmp` 余 `37G`（总 `117G`）。收尾前快照见 `logs/df-mac.log` 与 `logs/df-orb.log`。
* 工具链：OrbStack Linux 内钉选 Lean 4.36.0、Lake 5.0.0（`/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin`）。
* 依赖隔离：按基线 `formal_math/verification/runner/README.md`「普通构建」规则，从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `cp -a` 复制独占副本至 `/var/tmp/fm-pre-w4-audit-verify-fm84/packages`，校验全部符号链接落于副本内部并核对 `realpath` 后软链到工作检出的 `formal_math/.lake/packages`。构建全程使用 `lake build --offline --wfail`，副本保持只读，未向金源写入，未重编 Mathlib。
* 纪律确认：未在共享主检出 `/Users/silencehan/Projects/NewChanlun` 执行任何写操作、`git fetch` 或建工作树；未修改任何草稿；未触碰旧目录 `formal/`；未跑 `cargo`、`rustc` 或七步闸门；收尾已清理 OrbStack 工作目录 `/var/tmp/fm-pre-w4-audit-verify-fm84/`。

## 3. 五条封闭清单汇总与分层规则依据

### 3.1 清单 1（编译、公理、禁用记号与选项）

* 7 个草稿模块全部执行 `lake build --offline --wfail <模块>` 通过，零警告零错误（详见 `logs/06_build_all_and_axioms.log`）。
* 全部 24 条公开 `theorem` 与 1 条公开 `abbrev`（`Fm84Pending.exactExtensionImage`）的 `#print axioms` 输出均仅含 `{propext, Quot.sound, Classical.choice}` 的子集或无公理。
* 静态扫描（`scripts/07_static_audit.py`，`logs/07_static_audit.log`）与逐行人工阅读确认：7 个文件均不含 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`、`prelude`、`meta import`、`import all`、旧式 `(config := ...)` 或 `+native`。`decide +kernel` 为合法内核求值（见 `Auditor/Shape.lean:172-179` 仅禁 `native`）。

### 3.2 清单 4（引文）

* 静态扫描与逐行核读确认，7 个 Lean 草稿文件的文档串及注释均未出现任何博文课行号或原文摘引，7 个文件均为「无引文」。

### 3.3 清单 5（模块分层、落点、命名空间与重名检查）

依据基线源码规则逐条核对：
* 角色路径白名单：`formal_math/verification/precheck/precheck.py:36-37` 规定 `audit` 分支允许 `formal_math/Chan/Audit/Math/`、`formal_math/Chan/Audit/Separation/`、`formal_math/Chan/Audit/Cases/` 与 `formal_math/ChanTest/`。本次 4 个文件落 `Chan/Audit/Math/`、3 个文件落 `Chan/Audit/Separation/`，全部合法。
* 头部与外部库规则：`formal_math/verification/auditor/Auditor/Headers.lean:26,37-62` 规定首行必须 `module`、禁止 `prelude`/`meta import`/`import all`，可信目录允许导入 `trustedRoots`（`Chan` 等）与 `libraryRoots`（`Init`、`Std`、`Mathlib`、`Batteries`）。7 个文件首行均为 `module`，均带 `@[expose] public section`（对齐 `Auditor/Shape.lean:206-210` 与同目录既有文件 `LiteralRefutations.lean`、`MainlinePenRefutations.lean`、`CenterChoice.lean`），外部导入仅 `Fm84M14.lean` 私有导入了 `Mathlib.Tactic.{FieldSimp, Positivity, Linarith}`。
* 通道依赖与传递闭包规则：`formal_math/verification/runner/run.py:2733-2783` 定义 `AUDIT_LANES = {"Chan.Audit", "Chan.Audit.Literal"}`，允许 `AUDIT_LANES` 直接及传递导入 `FOUNDATION | PROOF_LANES | AUDIT_LANES`（即 `Chan.Defs`、`Chan.Proxy`、`Chan.Hypotheses`、`Chan.Thm`、`Chan.Proofs`、`Chan.Exec`、`Chan.Audit`、`Chan.Audit.Literal`），禁止指向 `ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore`。脚本 `scripts/09_check_import_closure.py` 对全部 7 个模块算出的直接导入与完整传递闭包均无违规边（`logs/09_check_import_closure.log`）。
* 命名空间与重名检查：7 个文件分别采用与模块路径完全对应的命名空间 `Chan.Audit.Math.Fm84*` / `Chan.Audit.Separation.Fm84*`，与同目录现有文件写法一致；遍历基线全部 Lean 文件核对，无任何模块名或命名空间重名（`logs/07_static_audit.log`）。

## 4. 逐文件逐定理核验表

| 文件与声明 | 对应条目 | 1. 编译与公理 | 2. 是否说明所称分离或否定 | 3. 输入来源与合法性核验 | 4. 引文 | 5. 分层落点 |
|---|---|---|---|---|---|---|
| `Fm84EmptyTower.legacyExistenceByEmptyTower` | B-24、附录 1 | 通过；`[propext, Quot.sound]` | 是：对任意规则、方向策略与抽取器，删去现行 `DecompExistsSpec` 首块进展条件后的旧存在式总由空塔平凡成立且 `t.cuts = []`。 | 全称量化任意参数，见证塔用主干 `emptyTower`，合法性由主干 `validDecomp_emptyTower` 证出。 | 无引文 | 合规 |
| `Fm84EmptyTower.silentExistenceByEmptyTower` | B-24、B-32 | 通过；`[propext, Quot.sound]` | 是：静默规则 `silentRule` 无候选，现行带首块进展前件的 `DecompExistsSpec` 仍被空塔满足。 | 全称量化任意 `dir`/`extract`，规则用主干 `silentRule`，塔用 `emptyTower` 并由 `validDecomp_emptyTower` 证合法。 | 无引文 | 合规 |
| `Fm84EmptyTower.emptyTowerCannotSupplyFirstCut` | B-24、附录 1 | 通过；`[propext, Quot.sound]` | 是：当底层起点 0 存在合法块尾时，空塔不能满足现行 `DecompExistsSpec` 的首块进展后件。 | 全称量化任意满足 `hasFirst` 的 `r`/`dir`/`b`，使用主干 `emptyTower` 与 `r.ends`/`r.rank`。 | 无引文 | 合规 |
| `Fm84M14.twoPricesDifferentSigns` | B-25、附录 3 | 通过；`[propext]` | 是：在 `[0, 1]`、`k=2`、细档 `(3,4,3)`、粗档 `(1,2,2)` 上证否逐点符号一致 `m14_seriesSignAgree`。 | 具体两点行情 `[0, 1]` 经 `m14_macdHistSeries` 与 `m14_downsample` 算出。 | 无引文 | 合规 |
| `Fm84M14.proxyOnTwoPrices` | B-25、附录 3 | 通过；`[propext, Classical.choice, Quot.sound]` | 是：在主干首值播种代理 `Chan.Proxy.macdSeq` 上，同一 `[0, 1]` 细档 `(3,4,3)` `t=1` 柱严格为正、下采样粗档 `(1,2,2)` `t=0` 柱为零。 | 具体行情 `[0, 1]` 与下采样结果 `[1]` 喂入主干 `Chan.Proxy.macdSeq` 及 `MacdParams.firstValue` 算出。 | 无引文 | 合规 |
| `Fm84M14.refutePointwiseSignEquiv` | B-25、附录 3 | 通过；`[propext, Classical.choice, Quot.sound]` | 是：对全部合规粗档参数（`2 ≤ k, 1 ≤ fast < slow, 1 < sig`）及存在量词内全部合规细档参数证否 `m14_pointwiseSignEquivStrengthenedProposal`（详核见第 5.1 节）。 | 对任意 `k ≥ 2` 构造脉冲行情 `List.replicate (k-1) 0 ++ [1]`，经 `m14_macdHistSeries` 与 `m14_downsample` 精确算值并换算回 `ExactRat.lt`。 | 无引文 | 合规 |
| `Fm84B31.strengthenedPullbackClosure` | B-31（M19b D0） | 通过；无公理 | 是：直接证成 `m19bD0_strengthenedPullbackClosure`，依次使用 `monotone`、`symmetric`、`timeInvariant`。 | 对任意满足三条公设的模型全称量化。 | 无引文 | 合规 |
| `Fm84B31.pairwiseFiniteSeparation` | B-31 | 通过；`[propext, Classical.choice, Quot.sound]` | 是：同一行情同一核 `[12,14]` 上，向下离开段（终价 5）力度 9 且随后回核，向上离开段（终价 16）力度 4 且余下段不回核。 | 10 点行情 `path` 经主干 `klineOverlapBase` 算得 9 段 `xs`，经 `Center.window? xs 0 3` 成核，经 `evalForce` 算两段力度，未用 `B31PairwiseLeaveCase`。注：核验见第 6 节 NOTES。 | 无引文 | 合规 |
| `Fm84B31.pairwiseUpperSuffixOutside` | B-31 | 通过；`[propext, Quot.sound]` | 是：将 `path` 末价 15 常数延续为 `extendedPrice`，证得所有 `8 < t`（向上离开段 `xs[7]` 之后）均严格大于核上沿 14，既不落核也不触沿。 | 由同源 `path` 延伸构造。注：核验见第 6 节 NOTES。 | 无引文 | 合规 |
| `Fm84B37.seedCore` | B-37、附录 4 | 通过；`[propext]` | 是：验证交替折线首三段经 `Center.window?` 成功成核且核为 `[2, 8]`。 | 周期整数折线 `price` 经主干 `Seg.ofBounds` 与 `Center.window?` 算出。注：起草报告逐组表未列此名，见第 6 节 NOTES。 | 无引文 | 合规 |
| `Fm84B37.countBoundary` | B-37、附录 4 | 通过；无公理 | 是：验证 `b37_classifyOscillationCount` 在 9 处落入 `withinNineCount 9`、在 10 处落入 `upgradedBeyondNine 10`。 | 直接对字面分类函数求值。 | 无引文 | 合规 |
| `Fm84B37.withinNineWindow` | B-37、附录 4 | 通过；`[propext, Quot.sound]` | 是：证成 `b37_withinNineWindowMayStayInside`，头 9 次合法次级震荡中点均在核 `[2, 8]` 内。 | 同源交替折线 `price` 经 `Seg.ofBounds` 与 `Center.window?` 得出核 `[2, 8]` 与 `osc n` 值域。 | 无引文 | 合规 |
| `Fm84B37.refuteNoUpgradeBoundary` | B-37、附录 4 | 通过；`[propext, Quot.sound]` | 是：证否剥离升级与活性后的边界模型 `b37_noUpgradeBoundaryModelExitProposal`。 | 同一无限折线 `price` 导出的核与 `osc n`，逐项证成 `b37_validSubOscillation` 与中点不越界。 | 无引文 | 合规 |
| `Fm84B37.endingGeometryDoesNotSupplyMonitor` | B-37、附录 4 | 通过；`[propext, Quot.sound]` | 是：在 `[2,8,2,8,2,12,10]` 上，正式 `thirdAt .up` 成立，离开段 `[2,12]` 相交但中点 7 未越界，回试段 `[10,12]` 中点 11 越界但已脱核不满足 `b37_validSubOscillation`。 | 7 点行情经主干 `klineOverlapBase`、`Center.window? xs 0 5`、`Center.thirdAt` 算出。 | 无引文 | 合规 |
| `Fm84B37.midpointExitWithoutThird` | B-37、附录 4 | 通过；`[propext, Quot.sound]` | 是：在 `[2,8,2,8,2,16,8]` 上，离开段与回试段均满足相交且中点越界，但正式 `thirdAt .up` 不成立。 | 7 点行情经主干 `klineOverlapBase`、`Center.window? xs 0 5`、`Center.thirdAt` 算出。 | 无引文 | 合规 |
| `Fm84BasesAndRules.differentBasesDifferentFirstLayer` | B-26、B-29 | 通过；`[propext, Quot.sound]` | 是：同一 12 根点值 K 线，线段基底 0 段且默认九段无候选，分型直连 9 段且确认首块 `[0, 9)`。 | 具体 12 根 K 线经主干 `segmentBase`、`fractalDirectBase`、`carryNineRule` 算出。 | 无引文 | 合规 |
| `Fm84BasesAndRules.differentBasesDifferentDepth` | B-26 | 通过；`[propext, Quot.sound]` | 是：同一行情两基底上的两座塔均合法且局部规范，切点行数分别为 0 与 1。 | 由上述两基底经 `emptyTower` 与 `mkOneRowTower` 构造，并在本定理中同时经主干 `ValidDecomp` 与 `IsLocalCanonical` 核验为真。 | 无引文 | 合规 |
| `Fm84BasesAndRules.differentRulesDifferentFirstCut` | B-29、B-32 | 通过；`[propext, Quot.sound]` | 是：同一分型直连 9 段底层上，默认九段规则占优首块尾为 9 非 3，`cleanSplitRule` 占优首块尾为 3 非 9。 | 复用 `fractals.seq.items`，调用主干 `carryNineRule.preferred` 与 `cleanSplitRule.preferred`。 | 无引文 | 合规 |
| `Fm84Pending.twoExtensionReads` | B-28 | 通过；`[propext, Quot.sound]` | 是：同一 8 段前缀 `initial` 当下读数为 `false`，追加 `[0]` 仍为 `false`，追加 `[1]` 变为 `true` 且占优，`sampleCandidatesOn` 得 `[false, true]`。 | 具体价格前缀与两个延拓经主干 `klineOverlapBase`、`cleanSplitRule`、`sampleCandidatesOn` 算出。 | 无引文 | 合规 |
| `Fm84Pending.exactExtensionImage`（`abbrev`） | B-28 | 通过；`[propext, Classical.choice, Quot.sound]` | 是：构造主干 `PendingCandidates cutConfirmed initial (fun _ => True)` 实例，证得全延拓精确像为 `[false, true]` 且无重复。 | 基于同源 `cutConfirmed` 与两个具体延拓 `[0]`、`[1]`。注：该项为 `abbrev` 而非 `theorem`，见第 6 节 NOTES。 | 无引文 | 合规 |
| `Fm84Pending.currentReadNotConfirmed` | B-28 | 通过；`[propext, Quot.sound]` | 是：证否主干全延拓不变性 `Confirmed cutConfirmed initial`。 | 基于同源 `cutConfirmed` 与延拓 `[1]`。 | 无引文 | 合规 |
| `Fm84Pending.completedCanonical` | B-28 | 通过；`[propext, Quot.sound]` | 是：追加 `[1]` 后的快照塔满足主干 `ValidDecomp` 与 `IsLocalCanonical`，切点表为 `[[0, 3, 6, 9]]`。 | 由 `base (initial ++ [1])` 与 `mkOneRowTower` 构造，并由主干 `ValidDecomp` 与 `IsLocalCanonical` 双重核验为真。 | 无引文 | 合规 |
| `Fm84TiedCuts.tieRuleInterfaceLaws` | B-24、B-32 | 通过；`[propext, Classical.choice, Quot.sound]` | 是：证明平局规则 `tieRule` 满足主干全部接口律 `InterfaceLaws`，确保否定 `CanonicalUniqueSpec` 不靠前件空真。 | 对手构规则 `tieRule` 执行主干 `InterfaceLaws` 合法性核验。注：起草报告逐组表未列此名，见第 6 节 NOTES。 | 无引文 | 合规 |
| `Fm84TiedCuts.tiedFirstCuts` | B-24、B-32 | 通过；`[propext, Quot.sound]` | 是：四段折线上单行塔 `[0, 3]` 合法，同时首块占优尾 `winners` 为 `[3, 4]` 并列平局。 | 4 段价格 `[0,2,0,2,0]` 经基线 `prices` 生成 `AltSeq Nat`（已证交替），`tower` 经主干 `ValidDecomp` 核验为真。注：见第 6 节 NOTES。 | 无引文 | 合规 |
| `Fm84TiedCuts.existsWithoutCanonicalUnique` | B-24、B-32 | 通过；`[propext, Classical.choice, Quot.sound]` | 是：对 `(tieRule, .firstSegment, extract)` 同时证得现行带进展条件的 `DecompExistsSpec` 与 `¬ CanonicalUniqueSpec`。 | 组合 `tieRuleInterfaceLaws`、`tiedFirstCuts` 与常值抽取器 `extract`。注：见第 6 节 NOTES。 | 无引文 | 合规 |

## 5. 专项核对：M14 量化范围、「不适用」「未决」与台账建议

### 5.1 M14 否证的量化范围核对

对照 `Chan/Audit/Literal/DynamicsAndAudit.lean:325-339`：
`m14_pointwiseSignEquivStrengthenedProposal k fast slow sig` 的定义为蕴含式：前件为 `k ≥ 2 → 1 ≤ fast → fast < slow → sig > 1`，后件为 `∃ fast' slow' sig', fast < fast' ∧ slow < slow' ∧ fast' < slow' ∧ sig' > 1 ∧ sig ≤ sig' ∧ ∀ ps : List Int, m14_seriesSignAgree ...`。

核对 `Fm84M14.refutePointwiseSignEquiv`（`Fm84M14.lean:208-218`）：
* 粗档量化范围：定理对任意满足 `2 ≤ k`、`1 ≤ fast`、`fast < slow`、`1 < sig` 的 `(k, fast, slow, sig)` 全称证出 `¬ m14_pointwiseSignEquivStrengthenedProposal k fast slow sig`。因为原定义是蕴含式，不满足上述四个前提的参数会使原命题空真而不可否证；因此该定理精确覆盖了全部合规粗档参数。
* 细档量化范围：在反证展开存在量词 `⟨f, g, d, hf', _, hfg, hd, _, same⟩` 后，`impulseDisagrees` 仅需 `1 ≤ f`（由 `1 ≤ fast < f` 推出）、`f < g`、`1 < d` 即推出矛盾，故完整覆盖全部合规细档参数（且无需额外细档约束）。
* 代数换算与行情核验：取 `ps = List.replicate (k - 1) 0 ++ [1]`（长 `k`），`m14_downsample k ps = [1]`，粗档首柱因首值播种恒为 `0`；细档前 `k - 1` 步各线均为 `0`，末点 `DIF = 2/(f+1) - 2/(g+1) > 0`，`hist = (1 - 2/(d+1)) * DIF > 0`。经正分母有理映射 `value : ExactRat → ℚ` 严格推回 `y.num > 0` 与 `ExactRat.lt (ExactRat.ofInt 0) y`，与粗档零柱符号矛盾。
* 结论：起草工位「M14 否证覆盖全部合规参数」的说法**成立**。

### 5.2 七组「性质上不适用」判断逐项核对

| 组 | 台账现状（`audit_status` / `target_audit_status`） | 起草方理由摘要 | 非作者核对结论 |
|---|---|---|---|
| B-27 | `null` / `已分离` | 一词多义术语归属属文献与术语表问题，行情反例无法判归属；已有部分代码分流但未见 `Chan.Defs.Glossary`；建议实际留 `null`、数学目标置空。 | **成立**。实查 `Chan/Defs/` 确无 `Glossary.lean`；一词多义不是行情反例靶。是否把 `target_audit_status` 置空属台账元数据口径，交 `decl` 收尾 PR 定夺。 |
| B-30 | `null` / `已分离` | 原典缺显式公理表与区分假设/契约/定理属元层面审计，行情反例不适用；未见 `Chan.Defs.Axioms`；建议实际留 `null`、数学目标置空。 | **成立**。实查 `Chan/Defs/` 确无 `Axioms.lean`；行情无法证成或否证原典是否列出公理表。`target_audit_status` 调整同交 `decl` 收尾 PR。 |
| B-33 | `不可证伪` / `不可证伪` | 利润最大定理未给定策略空间、交易成本、市场假设与利润口径；保留 `不可证伪`。 | **成立**。对象与约束均未定义，无法形式化证否，与台账一致。 |
| B-34 | `不可证伪` / `不可证伪` | 其余未证全称宣称未给出对象定义与评价关系；开放研究问题不写成已否证；保留 `不可证伪`。 | **成立**。与 `formalization.yaml` 描述一致。 |
| B-35 | `不可证伪` / `不可证伪` | 无样本空间、试验单位或概率模型，行情个例不能检验经验频率数字；保留 `不可证伪`。 | **成立**。单条或有限条构造行情不能在形式逻辑里否证未定义统计模型的概率断言。 |
| B-39 | `null` / `已分离` | 同句并置必然与概率词属文本语气拆分，缺总体与统计模型，行情反例不适用；建议实际留 `null`、数学目标置空。 | **成立**。属文献修辞剖析而非几何可判命题；实际留 `null` 充分，`target_audit_status` 置空建议交 `decl` 收尾 PR 裁定。 |
| B-40 | `null` / `null` | 权证安全底线依赖发行人行为假设，按总计划排除，与缠论结构无关；保留两个 `null`。 | **成立**。与 `formalization.yaml` `disposition: 排除` 完全一致。 |

### 5.3 B-37 实际终结层「未决」核对

* 全仓检索基线 `Chan/Defs/`、`Chan/Proofs/`、`ChanTest/` 确认：`Chan/Defs/Center/Center.lean`（M5）仅提供静态中枢结构 `Center`、`window?`、`firstShapeIndex?`、`thirdAt`、`departureIndex?`、`destroyed`，不提供绑定同一中枢监控对象、同级计数（`≤ 9`）、升级状态与实际结束次级震荡区间的读取器；`Chan/Defs/Level/CarryNine.lean` 负责切块进位，非单一中枢 `Zn` 监控器。
* 草稿 `Fm84B37` 中的 `endingGeometryDoesNotSupplyMonitor` 与 `midpointExitWithoutThird` 在两个 7 点行情上以主干 `klineOverlapBase`、`Center.window?`、`Center.thirdAt` 机检验证：有正式第三类买点时，离开段 `[2, 12]` 中点未越界而回试段 `[10, 12]` 脱核不满足 `b37_validSubOscillation`；回试段 `[8, 16]` 满足相交且中点越界时，正式第三类买点又不成立。由此实证不能在缺 M5 监控接口时强行指定任一段作为终结次级震荡。
* 结论：起草方对 B-37 已有字面靶（`countBoundary`、`withinNineWindow`、`refuteNoUpgradeBoundary`）交付完整证书，并将「实际终结层」记为未决、建议组级 `audit_status` 暂留 `null`、目标保持 `已分离`，**判断成立且审慎**。

### 5.4 其余各组与附录条目台账建议核对及基线引用核实

* 对起草报告中引用的全部 34 条基线已有声明名运行 Lean `#check`（`scripts/08_verify_report_refs.sh`，`logs/08_verify_report_refs.log`），全部存在且类型与报告描述吻合。
* B-24、B-25、B-26、B-28、B-29、B-32：采用对应草案后建议 `audit_status: 已分离`（B-25 另注明 M14 加强子项已否证），证据均充分覆盖 `formalization.yaml` 对应条目要求。
* B-31：采用 `Fm84B31` 草案后建议 `audit_status: 已分离`，证据覆盖 M19b D0 封闭证明与同源行情几何反模型两路；因草案依 #2598 第 3 项未对自由记录版 `b31_localPairwiseArgumentUnforced` 交卷，建议下游登记时在 `history_revision` 注明该取舍。
* B-36、B-38：实查 `Chan/Audit/Math/LiteralRefutations.lean:295-423`，既有否证定理与补充见证完整存在，保留 `已否证` 成立。
* 附录第七节 4 项：第 1 项（空塔，入 `Fm84EmptyTower`）、第 2 项（D2 复用 `ChanTest.Closeout2322Witnesses` 两定理原位登记，经核实 `HISTORY.md:21` 已以 L11 登记但缺「M19b D2」标签，且 `run.py:2774-2775` 禁止 `Chan.Audit` 导入 `ChanTest`/`ChanDyn`）、第 3 项（M14，入 `Fm84M14`）、第 4 项（B-37，入 `Fm84B37` 且终结层未决）均成立。

## 6. NOTES 与观察

1. **`Chan/Audit/Math/Fm84B31.lean`（PASS+NOTES）**：
   * `pairwiseFiniteSeparation` 在定理陈述里检查了前三段成核 `Center.window? xs 0 3 = some (12, 14)`，未在陈述内显式写出 `Center.window? xs 0 8` 仍为 `some`（本轮已额外实测确认为 `some (0, 8, 12, 14)`，两离开段确属同一未破坏延伸中枢），且 `pairwiseUpperSuffixOutside` 的 `8 < t` 未在类型签名中与 `xs[7].source.last = 8` 直接绑定（已实测两者相等）。
   * 回核谓词 `returned` 为模块内局部落核定义，`pairwiseUpperSuffixOutside` 则证严格高于核上沿 14（同时排除落核与触沿），未直接对接主干 `DivCrossedCore`/`DivTouchedCore`。
   * 下游登记 B-31 为 `已分离` 时，应在 `history_revision` 明确说明为何未证 `literal_lean_defs` 中的自由布尔记录命题 `b31_localPairwiseArgumentUnforced`。
2. **`Chan/Audit/Math/Fm84B37.lean`（PASS+NOTES）**：
   * 公开前置定理 `seedCore` 未列入起草报告的逐组记录表（仅列入其余 5 条），核验已补齐检查。
   * 无限交替折线 `leg` 使用主干 `Seg.ofBounds` 逐段构造而非调用有限列表接口 `klineOverlapBase`（因 `b37_noUpgradeBoundaryModelExitProposal` 量化无限流 `Nat → SubOscillation`），而两条有限几何对照则经 `klineOverlapBase`、`Center.window?`、`Center.thirdAt` 算出，分工合理。
3. **`Chan/Audit/Separation/Fm84Pending.lean`（PASS+NOTES）**：
   * `exactExtensionImage` 在源码中为 `abbrev`（`PendingCandidates` 结构值）而非 `theorem`，起草报告逐组表中与其余 `theorem` 并列列出未作标注；类型与语义均无问题。
4. **`Chan/Audit/Separation/Fm84TiedCuts.lean`（PASS+NOTES）**：
   * `extract : History Nat → AltSeq Nat` 为忽略历史参数的常值抽取器（沿用基线 `Closeout2322Regressions.Ties` 与 `CanonicalTowerExistence.extractPos` 写法），四段折线经基线 `prices [0, 2, 0, 2, 0]` 构造。
   * 同文件另两条公开前置定理 `tieRuleInterfaceLaws` 与 `tiedFirstCuts` 未列入起草报告逐组表 B-24 行，核验已补齐检查。
5. **一般观察**：
   * `Fm84M14.refutePointwiseSignEquiv` 的反例脉冲长度为 `k`（仅 1 个粗周期收盘，粗档首柱因首值播种必为 0）；在字面命题 `∀ ps : List Int` 下完全合法，且起草报告已如实说明边界。
   * B-27、B-30、B-39 三组「是否将 `target_audit_status` 从 `已分离` 置空」属台账字段语义决定，不影响本轮见证核验结果，交下游 `decl` 收尾 PR 按台账规则定夺。
