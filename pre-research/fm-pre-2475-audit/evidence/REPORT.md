# 票 #2475 预研报告：FM 规范塔存在性、顶层条款与唯一性规格的下界

本报告面向仓库 `Newchanlun/NewChanlun` 票 #2475（目标提交基线 `d30836a667445adfa75ea4193db4a38af032f03f`），工作目录为 `/Volumes/AgentStorage/fm/tmp/fm-pre-2475-tower/`。全部 Lean 定理在 Lean 4.36.0 环境下以 `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true` 独立重编通过，零报错、零警告、零 `sorry`、零 `native_decide`、零新增公理，公理依赖均落在标准集合 `{propext, Classical.choice, Quot.sound}` 之内。主工作副本 `src/Chan/Defs` 全部 27 个文件未作任何修改，与固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 逐字节一致。

## 续做清点说明

接手时 `/Volumes/AgentStorage/fm/tmp/fm-pre-2475-tower/` 中已存在前序会话留下的 6 个研究文件（`Research/ChanExplore/{Greedy,Rules,TopZero,InterfaceLaws,LowerBound,ExistenceSummary}.lean`）、脚本 `lean-run.sh`、参考文档 `refs/{038-第38课,level_recursion,fenjie,zhongshu}.md`、主干源码副本 `src/` 及 `defs-before.sha256`、`defs-new4.sha256`。经逐文件核验与全量重编：

1. `Greedy.lean`、`Rules.lean`、`TopZero.lean`、`InterfaceLaws.lean`、`LowerBound.lean` 原已编过，本轮清缓存后从零串行重编全部通过，零警告、零违规公理。
2. `ExistenceSummary.lean` 接手时尚无 `.olean`（前序日志 `build-existence.log` 遗留 8 处报错，源码内已修完但未重编）；本轮重编验证通过后，进一步补齐了任意 `CarryNineParams` 满足五种下界规格、接口律与写法四B 闭环取塔、任意深度 `d + 1` 同级别规则旧规范失败、九段规则在 `timing = .seeded ∧ searchLead = true` 下的旧规范全称存在分水岭、下界外置与内置对比、以及规则侧候选 E-B 在深度 1 仍无旧规范塔的内核见证，全部零警告通过。
3. 本轮新增完成了 C 项独立草稿树替换试验（39/39 `Chan` 模块串行编过与 3,424/3,424 条 `FM-lock-v3` 语句锁全量对拍）、E 项第 38 课四步核对引文登记、F 项三份旧教义正本梳理、完整 `REPORT.md` 撰写与镜像同步。

---

## 一、结论汇总

### 核心结论

1. **A 项（唯一性规格的下界，核心）**：
   - 已用内核定理 `canonicalUniqueSpec_trivial_empty` 固定现状漏洞：切点恒为空的平凡谓词 `fun _ t => t.cuts = []` 对任意 `BlockRule`、`CoarseDirPolicy`、`extract` 都满足现行 `CanonicalUniqueSpec`。
   - 提出并比较了 5 种主下界写法（归为 4 档：塔顶零起点进展 `TopProgress`、逐层尾部穷尽 `LayerExhaust`、单向蕴含新规范 `ImplTopZero`、充要刻画 `IffTopZero`、移除自由参数并绑定新规范 `FixedTopZero`），外加下界置于 `InterfaceLaws` 之外的变体 `ImplTopZero_Outer`。
   - 证得严格层级链与关键**塌缩定理**（`spec_implTopZero_iff_iffTopZero`）：在存在性合取下，单向蕴含 `canonical h t → IsTopZeroCanonical t = true`（写法三）与充要刻画 `canonical h t ↔ IsTopZeroCanonical t = true`（写法四A）逻辑等价，自由参数 `canonical` 不再有任何非平凡自由度。写法一至写法三之间均给出了内核严格分离见证（`b6` 切 `[[0,3]]` 分离一与二，`bNonPref` 切 `[[0,5]]` 分离二与三）。
   - **推荐写法**：采用**写法四B**（`CanonicalUniqueSpec_FixedTopZero`），在后续 `decl` 票中将受锁 `IsLocalCanonical` 定义体改为顶层只查起点 0，并同步移除 `CanonicalUniqueSpec` 的自由参数 `canonical`，直接对更新后的 `LocalCanonicalDecomp` 陈述存在唯一。相对现行受锁声明，全仓 3,424 条语句锁中**恰好变更 2 条**：`Chan.Defs.Level.IsLocalCanonical` 与 `Chan.Defs.Limits.CanonicalUniqueSpec`（已实测对拍确认）。若因外部兼容需要保留四参签名，则以写法四A（且把下界置于 `InterfaceLaws` 之外）为等价替代。

2. **B 项（顶层条款两种写法的存在性汇总）**：
   - 在**顶层查全部起点**（现行 `IsLocalCanonical`）下，默认九段（`bC`）、无上限（`bN`）、同级别规则任意目标深度（`d = 0` 用 `bS`，`d + 1 ≥ 1` 委托默认九段用 `bC`、委托无上限用 `bN`）均存在严格交替共端的底层无塔反例。补充发现：对非默认九段参数 `p.timing = .seeded ∧ p.searchLead = true`，旧规范反而全称存在唯一（`old_local_exists_carry_seeded_searchLead`）；一旦关闭前导搜索（`searchLead = false`）或取默认 `coreBroken` 档，即出现旧规范无塔反例（`missing_carry_seeded_noLead`、`missing_C`）。
   - 在**顶层只查起点 0**（`IsTopZeroCanonical`）下，三条现行规则（包括任意 `p : CarryNineParams`、无上限 `noCapRule`、以及两者作委托规则的任意目标深度 `d : Nat` 同级别规则）对每个底层输入 `AltSeq` 均存在唯一规范塔（既切点唯一 `sameCuts` 又塔对象唯一 `a = b`），且在旧规范有塔时与旧塔切点完全一致（`z5`）。
   - 关于恢复塔是否为空塔：最短无塔见证 `bC`、`bN`、`bS` 在新规范下唯一塔均为零行空塔 `[]`；但在更长严格交替共端输入上，默认九段（22 段 `bC22`）、无上限（28 段 `bN28`）和深度 1 同级别规则（13 段 `bS1C`、17 段 `bS1N`）均存在「旧规范无塔、新规范恢复为非空塔」的内核见证（失败发生在深度 1 塔顶）。仅深度 0 的同级别规则全称必然恢复为空塔（`sameLevel0_no_nonempty_recovered`）。

| 规则族 | 顶层查全部起点（现行 `IsLocalCanonical`） | 顶层只查起点 0（候选 `IsTopZeroCanonical`） | 旧无塔输入在新规范下的塔形态 |
|---|---|---|---|
| 默认九段 `carryNineRule .default` | 有无塔反例：`missing_C`（`bC` 7 段）；对所有 `dir` 无旧塔 | 全称存在唯一：`z4_carry_all`、`z4_carry_param_all`（宇宙多态） | 可为空塔（`z6_carry` on `bC`），也可为非空塔（`recovered_C22` on 22 段 `bC22`） |
| 任意参数九段 `carryNineRule p` | 参数分水岭：`timing = .seeded ∧ searchLead = true` 时全称存在唯一（`old_local_exists_carry_seeded_searchLead`）；`searchLead = false` 或 `.default` 有反例（`missing_carry_seeded_noLead`、`missing_C`） | 全部 `p : CarryNineParams` 全称存在唯一：`z4_carry_param_all` | 视 `p` 与输入而定（默认档见上行） |
| 无上限 `noCapRule` | 有无塔反例：`missing_N`（`bN` 7 段）；对所有 `dir` 无旧塔 | 全称存在唯一：`z4_nocap_all`（`Type 0`，因锁定源码为 `BlockRule.{0}`） | 可为空塔（`z6_nocap` on `bN`），也可为非空塔（`recovered_N28` on 28 段 `bN28`） |
| 同级别 `sameLevelRule 0 sub` | 对任意 `sub` 有无塔反例：`missing_S_any`（`bS` 4 段） | 无条件全称存在唯一（`z4_sameLevel_carry_all 0` 等） | 全称必然恢复为空塔（`sameLevel0_no_nonempty_recovered`） |
| 同级别 `sameLevelRule (d+1) sub` | 委托默认九段用 `bC`、委托无上限用 `bN` 均无旧塔（`sameLevel_succ_empty_carry` / `_nocap`） | `sub` 满足确定性与三段下界时全称存在唯一（`z4_sameLevel_carry_param_all`、`z4_sameLevel_nocap_all`） | 可为空塔（`bC`/`bN`），也可为非空塔（`d = 1` 时 `recovered_S1C` 13 段、`recovered_S1N` 17 段） |

3. **C 项（草稿树替换试验）**：
   - 在独立副本 `swap-experiment/` 仅替换 `IsLocalCanonical` 定义体末两行为 `(r.ends levels.length top.items [] 0).isEmpty`，单核串行编译全部 39 个 `Chan` 模块（含 `Chan.Audit.Separation.CenterChoice` 与 `Chan.Proofs.Fm10bExpandBranch`），结果 39/39 全部通过，零警告。
   - 按 `EnvGates.lean` 同款 `FM-lock-v3` 算法对全仓 3,424 条语句锁逐条核对：3,423 条精确不变，**唯一发生变化的锁条目为 `Chan.Defs.Level.IsLocalCanonical`**，0 条消失，0 条新增。
   - `Chan` 全 39 模块中 `IsLocalCanonical` 共有 3 个引用者（直接：`IsCanonical`、`isLocalCanonical_eq_of_sameCuts`；间接：`LocalCanonicalDecomp`），三者均不依赖旧顶层全起点条款，源码无需改动即可通过编译，但 `IsCanonical` 与 `LocalCanonicalDecomp` 的外延语义随之放宽。`CanonicalUniqueSpec` 在 `Chan` 内外（含 `ChanTest`、`ChanDyn`、`ChanChallenge`、主干 `ChanExplore`）引用者均为 0。

4. **D 项（`InterfaceLaws` 五项的现状）**：
   - **全部 15/15 项（三条现行规则乘以五项接口律）均已在 `Research/ChanExplore/InterfaceLaws.lean` 由 Lean 内核证明完毕**，不再有未知项或反例。具体覆盖：任意 `p : CarryNineParams` 的 `carryNineRule p`、锁定 `noCapRule`（`Type 0`）、任意 `d : Nat` 的 `sameLevelRule d sub`（当 `sub` 满足接口律时；且 `d = 0` 时对任意 `sub` 无条件成立）。
   - 结合 D 项的 `InterfaceLaws` 定理与 A 项的规格，已在 `ExistenceSummary.lean` 证出 4 条闭环定理（`closed_unique_from_fixed_*`）：下游经 `CanonicalUniqueSpec` 取唯一规范塔不再受 `InterfaceLaws` 前件阻塞。

5. **E 项（规则侧问题登记，只登记不裁）**：
   - 对 `docs/chanlun/text/blog/038-第38课.md`（正文界在第 44 行）完成四步核对引文：正文 `:18`、`:22`、`:24`、`:26`、`:28` 规定了某级别不定义中枢延伸、允许盘整加盘整及唯一性，但未明文规定起点处首三段不成核而后续三段成核时前导段的归属。
   - 登记三个候选读法（E-A 现行锚死起点、E-B 搜前导段并吸收进块、E-C 跳过前导段但不吸收）在 `1,0,3,2,3` 上的内核求值结果，并证明候选 E-B 在深度 1 上仍无法恢复旧规范存在性（`ruleSide_absorbLead_depth1_missing_old`），证实规则侧前导问题与规范侧顶层条款相互独立。

6. **F 项（旧教义既有裁定旁证）**：
   - 完整核查 `.chanlun/definitions/level_recursion.md`、`fenjie.md`、`zhongshu.md`。旧教义在「级别由递归定义、最高层允许未完成段、造唯一读可多、同级别分解在目标层不延伸」方面与本票方向一致；在「续扫锚跳过突破段（Z-5）、≥9 段本级重切（Z-4）、严格 `ZD < ZG`（Z-2）、破坏须两段（S-3）」上与现行 `formal_math` 块划分和默认九段规则存在建模差异；对「塔顶全起点与起点 0 条款之争」以及「同级别规则遇到不成核前导段如何归属」均未直接裁定。

---

## 二、A 项各写法的比较表

### A1 现状漏洞（内核定理）

现行受锁定义 `Chan.Defs.Limits.CanonicalUniqueSpec`（`Chan/Defs/Limits/Liveness.lean:51-55`）为：

```lean
def CanonicalUniqueSpec (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule → ∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
    ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val
```

由于未对参数 `canonical` 施加任何非平凡性下界，`PreTower.LowerBound.canonicalUniqueSpec_trivial_empty` 已以标准公理 `[propext, Quot.sound]` 证明：对任意 `r`、`dir`、`extract`，传入 `fun _ t => t.cuts = []` 后现行 `CanonicalUniqueSpec` 恒成立（因为零行空塔 `emptyTower` 恒满足 `ValidDecomp`）。

### A2 候选下界写法说明

在 `Research/ChanExplore/LowerBound.lean` 与 `Research/ChanExplore/ExistenceSummary.lean` 中，设计并形式化比较了以下写法（其中写法三另附外置变体三外）：

1. **写法一 `CanonicalUniqueSpec_TopProgress`（塔顶零起点进展）**：
   在 `InterfaceLaws rule →` 右侧合取 `∀ h t, canonical h t → TopZeroExhaust t`，其中 `TopZeroExhaust t` 要求还原后的塔顶满足 `r.ends levels.length top.items [] 0 = []`。逆否语义为：只要某层从起点 0 起规则给出合法块尾，塔就不得停在该层而必须继续切分。
2. **写法二 `CanonicalUniqueSpec_LayerExhaust`（逐层尾部穷尽加塔顶零起点穷尽）**：
   在写法一基础上再要求每个已完成层自末切点起不再成块（`LayerExhaustive t`），但不强制层内每块都按 `preferred` 择优。
3. **写法三 `CanonicalUniqueSpec_ImplTopZero`（单向蕴含 `IsTopZeroCanonical`）**：
   在 `InterfaceLaws rule →` 右侧合取 `∀ h t, canonical h t → IsTopZeroCanonical t = true`。
   - **外置变体（三外）`CanonicalUniqueSpec_ImplTopZero_Outer`**：把 `∀ h t, canonical h t → IsTopZeroCanonical t = true` 提到 `InterfaceLaws rule →` 之前，形成 `(∀ h t, canonical h t → IsTopZeroCanonical t = true) ∧ (InterfaceLaws rule → ...)`。
4. **写法四A `CanonicalUniqueSpec_IffTopZero`（充要刻画 `IsTopZeroCanonical`，保留四参签名）**：
   在 `InterfaceLaws rule →` 右侧合取 `∀ h t, canonical h t ↔ IsTopZeroCanonical t = true`。
5. **写法四B `CanonicalUniqueSpec_FixedTopZero`（移除自由 `canonical` 参数，直接绑定新规范）**：
   直接将规格改为三参，固定对 `TopZeroDecomp`（落地修改 `IsLocalCanonical` 定义体后即 `LocalCanonicalDecomp`）陈述 `InterfaceLaws rule → ∀ h, ∃ a, ∀ b, a.val.sameCuts b.val`。

### 关键数学关系与分离结果

- **层级蕴含链**：`四B ↔ 四A(IsTopZeroCanonical)`、`四A ↔ 三`（**塌缩定理** `spec_implTopZero_iff_iffTopZero`）、`三 → 二 → 一 → 现行无下界规格`。
- **塌缩定理的含义**：一旦下界强到要求 `canonical h t → IsTopZeroCanonical t = true`（写法三），再合取对每个历史存在规范塔，由于 `IsTopZeroCanonical` 本身无条件保证切点唯一（`z2`）且切点相同推出塔相等（`levelTower_eq_of_sameCuts`），`canonical h` 被迫与 `IsTopZeroCanonical` 逐点充要等价（写法四A）。也就是说，在「排除漏切块和非占优切法」的最低要求下，自由参数 `canonical` 已经失去一切实质自由度。
- **严格分离见证（说明写法一与写法二仍不够强）**：
  - 分离一与二：在 6 段折线 `b6 = prices [0,2,0,2,0,2,0]` 与 `sameLevelRule 0 noCapRule` 上，仅切首块的谓词 `t.cuts = [[0, 3]]` 通过写法一（`sep_topProgress_allows_oneBlock`，因为升到深度 1 后 `sameLevelRule 0` 不再成块），却扔掉了本层 `[3, 6)` 可切的第二块；写法二将其拒绝（`sep_layerExhaust_rejects_oneBlock`）。
  - 分离二与三：在 8 段折线 `bNonPref = prices [0,4,2,5,3,6,5,7,5]` 与默认九段规则上，`ends 0 = [(5, 0), (8, 2)]` 且从 5 起不再成块。固定切非占优块 `[[0, 5]]`（优先级 0 低于 2）的谓词通过写法二（`sep_layerExhaust_allows_nonPref`），但被写法三拒绝（`sep_implTopZero_rejects_nonPref`）。
- **下界内置与外置 `InterfaceLaws` 对比**：对满足 `InterfaceLaws` 的规则（三条现行规则均已证），外置与内置完全逻辑等价（`spec_implTopZero_outer_iff_inner`）；但在不满足 `InterfaceLaws` 的坏规则 `badNoLawsRule` 上，内置写法因假前件空虚放行 `cuts = []`，而外置写法可直接拒绝（`badNoLawsRule_inner_vacuous_vs_outer_rejects`）。
- **退化空抽取器边界**：若 `extractBase` 恒返回空底列 `emptyBase`（长度 0），则 `t.cuts = []` 与 `IsTopZeroCanonical t = true` 外延等价（`trivial_empty_iff_topZero_on_emptyBase`），此时任何只对 `extractBase h` 量化的下界都不能也不应区分两者；一旦 `extractBase` 的像中存在至少一条起点 0 有块尾的输入（如 `extractPos`），写法一至四A 全部在内核中排除平凡谓词。

### A 项各写法比较表

| 写法 | 下界形式 | 排除平凡谓词 `cuts = []`（非退化抽取器） | 挡住层内漏切（如 `b6` 切 `[[0,3]]`） | 挡住非占优块（如 `bNonPref` 切 `[[0,5]]`） | `IsTopZeroCanonical` 对三条规则满足 | 唯一性成立（加下界后） | 现行 `IsLocalCanonical` 是否满足 | 不满足 `InterfaceLaws` 的坏规则上能否排除平凡谓词 | 落地需改的受锁声明（全名） |
|---|---|---|---|---|---|---|---|---|---|
| 现行 `CanonicalUniqueSpec` | 无 | 否（`canonicalUniqueSpec_trivial_empty`） | 否 | 否 | 是（`z4_*`） | 是（对 `IsTopZeroCanonical`） | 否（三条规则有反例 `localCanonical_fails_specs_*`） | 否 | 0 条 |
| 写法一 `TopProgress` | 塔顶 `ends 0 = []`（内置） | 是（`trivial_empty_excluded_*`） | 否（`sep_topProgress_allows_oneBlock`） | 否 | 是（`*_satisfies_all_five`） | 对 `IsTopZeroCanonical` 是；对任意满足下界一的 `canonical` 不自动保证 | 下界子句满足（`z1`）；整体规格否（存在性失败） | 否 | 改 `IsLocalCanonical`（若同时落地）+ `CanonicalUniqueSpec`（或新增辅助） |
| 写法二 `LayerExhaust` | 逐层末切点无尾且塔顶 `ends 0 = []`（内置） | 是（`trivial_empty_excluded_*`） | 是（`sep_layerExhaust_rejects_oneBlock`） | 否（`sep_layerExhaust_allows_nonPref`） | 是（`*_satisfies_all_five`） | 对 `IsTopZeroCanonical` 是；对任意满足下界二的 `canonical` 不自动保证 | 下界子句满足（`z1`）；整体规格否（存在性失败） | 否 | 同上 |
| 写法三 `ImplTopZero` | `canonical h t → IsTopZeroCanonical t = true`（内置） | 是（`trivial_empty_excluded_*`） | 是 | 是（`sep_implTopZero_rejects_nonPref`） | 是（`*_satisfies_all_five`） | 是，且任何满足下界三的谓词自动切点唯一与塔相等（`unique_of_implTopZero`） | 下界子句满足（`z1`）；整体规格否（存在性失败） | 否（`badNoLawsRule_inner_vacuous_vs_outer_rejects`） | 2 条：`IsLocalCanonical`、`CanonicalUniqueSpec` |
| 写法三外 `ImplTopZero_Outer` | `canonical h t → IsTopZeroCanonical t = true`（外置） | 是（无需 `InterfaceLaws`） | 是 | 是 | 是（由 `spec_implTopZero_outer_iff_inner`） | 是（`unique_of_implTopZero`） | 下界子句满足（`z1`）；整体规格否（存在性失败） | 是（`badNoLawsRule_inner_vacuous_vs_outer_rejects`） | 2 条：`IsLocalCanonical`、`CanonicalUniqueSpec` |
| 写法四A `IffTopZero` | `canonical h t ↔ IsTopZeroCanonical t = true`（内置，四参） | 是（`trivial_empty_excluded_*`） | 是 | 是 | 是（`*_satisfies_all_five`） | 是（与写法三逻辑等价 `spec_implTopZero_iff_iffTopZero`） | 否：连充要下界本身亦被 `bC`/`bN`/`bS` 证伪（`localCanonical_not_iff_topZero`），整体规格亦否 | 否（若改外置则可排除） | 2 条：`IsLocalCanonical`、`CanonicalUniqueSpec` |
| **写法四B `FixedTopZero`（推荐）** | 移除 `canonical` 参数，直接绑定更新后的 `LocalCanonicalDecomp`（三参） | 是（类型层彻底不接受自由谓词；有零起点块尾时唯一塔必非空 `fixedTopZero_unique_nonempty_of_ends`） | 是（由 `DeterministicBlocks` 保证） | 是（由 `DeterministicBlocks` 保证） | 是（`*_satisfies_all_five`；含任意 `CarryNineParams`、无上限、任意深度同级别） | 是，且结合 D 项已证 `InterfaceLaws` 闭环无前件取塔（`closed_unique_from_fixed_*`） | 不适用（改 `IsLocalCanonical` 定义体后即指向新规范；若绑定旧 `LocalCanonicalDecomp` 则三条规则均失败） | 类型层无自由谓词参数可注入 | **恰好 2 条**：`Chan.Defs.Level.IsLocalCanonical` 与 `Chan.Defs.Limits.CanonicalUniqueSpec` |

### A4 推荐写法与理由

**推荐采纳写法四B（`CanonicalUniqueSpec_FixedTopZero`）**，即在后续 `decl` 票中同步做两处最小修改：
1. 将 `Chan.Defs.Level.IsLocalCanonical` 的顶层条款改为 `(r.ends levels.length top.items [] 0).isEmpty`。
2. 将 `Chan.Defs.Limits.CanonicalUniqueSpec` 的自由参数 `canonical` 移除，直接对 `LocalCanonicalDecomp rule dir (extractBase h)` 陈述存在与切点唯一：

```lean
def CanonicalUniqueSpec (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) : Prop :=
  InterfaceLaws rule → ∀ h, ∃ a : LocalCanonicalDecomp rule dir (extractBase h),
    ∀ b : LocalCanonicalDecomp rule dir (extractBase h), a.val.sameCuts b.val
```

**推荐理由（四点）**：
1. **数学必然性（塌缩定理）**：写法一允许层内偷停（`sep_topProgress_allows_oneBlock`），写法二允许绕开优先级规则（`sep_layerExhaust_allows_nonPref`），只有把下界提升到蕴含 `IsTopZeroCanonical`（写法三）才真正保住局部规范分解的语义。而塌缩定理 `spec_implTopZero_iff_iffTopZero` 证明，在存在性合取下写法三自动塌缩为写法四A（`canonical h t ↔ IsTopZeroCanonical t = true`），自由参数 `canonical` 实际上已经没有任何可选择的余地。
2. **结构彻底性**：去掉已经退化的 `canonical` 自由参数，从类型层面消除「传一个弱谓词过审」以及「坏规则上空虚满足」的接口隐患，同时与 `#2320` 裁定二（规范分解固定采用 `IsCanonical := IsLocalCanonical`，而 `IsGlobalCanonical` 明确不要求唯一）完全对齐。
3. **零下游破坏与最小锁面**：经全仓扫描与实测，`Chan.Defs.Limits.CanonicalUniqueSpec` 在全部 39 个 `Chan` 模块以及 `ChanTest`、`ChanDyn`、`ChanChallenge`、主干 `ChanExplore` 中的引用者均为 **0**。同时修改 `IsLocalCanonical` 与 `CanonicalUniqueSpec` 后，全仓 3,424 条语句锁中**恰好只有 2 条变更**（见 `logs/swap-with-spec-lock-diff.log`），其余 3,422 条逐位不变。
4. **若需保持四参签名兼容的备选**：若未来确实需要在同一入口上把外部自定义谓词喂给四参 `CanonicalUniqueSpec`，则应采纳**写法四A 的外置版**（`(∀ h t, canonical h t ↔ IsCanonical t = true) ∧ (InterfaceLaws rule → ...)`），其语义与写法四B 等价，且在坏规则上亦不空虚。

**相对现行受锁声明要改的陈述清单（共 2 条）**：
1. `Chan.Defs.Level.IsLocalCanonical`（`Chan/Defs/Level/Canonical.lean:33-40`）：类型不变，定义体末两行 `(List.range top.items.length).all (fun i => (r.ends levels.length top.items [] i).isEmpty)` 改为 `(r.ends levels.length top.items [] 0).isEmpty`。
2. `Chan.Defs.Limits.CanonicalUniqueSpec`（`Chan/Defs/Limits/Liveness.lean:51-55`）：移除第四参数 `canonical`，类型由四参变为三参，定义体中的 `CanonicalDecomp rule dir (extractBase h) (canonical h)` 改为 `LocalCanonicalDecomp rule dir (extractBase h)`。

---

## 三、每条定理的陈述原文

以下 6 个文件的全部公开定理及主要定义均按源码逐字摘录，变量上下文见各文件顶部。全部定理均已由 Lean 4.36.0 内核检验通过，无 `sorry`、无 `native_decide`、无白名单外公理（完整 `#print axioms` 输出见 `logs/AXIOMS.log`）。

### 文件 `Research/ChanExplore/Greedy.lean`

```lean
theorem walk_unique {p i a b} (ha : Walk r k xs p i a) (hb : Walk r k xs p i b) : a=b

theorem blocks_walk_aux (pre : List Nat) (i : Nat) (tail : List Nat)
    (h : DeterministicBlocks r k xs (pre ++ i :: tail) = true) :
    Walk r k xs pre.reverse i tail

theorem blocks_walk {marks} (h : DeterministicBlocks r k xs marks = true) :
    ∃ tail, marks = 0 :: tail ∧ Walk r k xs [] 0 tail

theorem unique_local_row {a b} (ha : DeterministicBlocks r k xs a = true)
    (hb : DeterministicBlocks r k xs b = true) : a=b

theorem mem_ends {p i j sc} (h : (j,sc) ∈ r.ends k xs p i) :
    i<j ∧ j≤xs.length ∧ r.rank k xs p i j = some sc

theorem winner_mem {p i j} (h : winners r k xs p i = [j]) :
    ∃ sc, (j,sc) ∈ r.ends k xs p i

theorem walk_exists (hd : DeterministicRule r) (p : List Nat) (i : Nat) :
    ∃ tail, Walk r k xs p i tail

theorem ascend_info (s : Stage P) (row lc : List Nat) (up : Stage P)
    (h : s.ascend dir row = some (lc,up)) :
    2≤lc.length ∧ row=lc.map (fun i => s.raw[i]?.getD 0)

theorem initial_nonempty {s : Stage P} {row lc up}
    (hs : s.ascend dir row = some (lc,up)) (hc : DeterministicBlocks r k s.items lc = true) :
    r.ends k s.items [] 0 ≠ []

theorem run_unique {k : Nat} {s : Stage P} {a b}
    (ha : Run r dir k s a) (hb : Run r dir k s b) : a=b

theorem run_of_realize {s top : Stage P} {rows lv} (hr : realize dir s rows = some (lv,top))
    (hrows : (lv.zipIdx k).all (fun e => DeterministicBlocks r e.2 e.1.1.items e.1.2) = true)
    (htop : (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true) :
    Run r dir k s rows

theorem run_of_canonical {base : AltSeq P} (t : LevelTower r dir base) (hc : IsLocalCanonical t = true) :
    Run r dir 0 (Stage.bottom base) t.cuts

theorem sameCuts_of_local {base : AltSeq P} (a b : LocalCanonicalDecomp r dir base) :
    a.val.sameCuts b.val

theorem walk_checks (pre : List Nat) {i tail}
    (w : Walk r k xs pre.reverse i tail) :
    ((i::tail).zipIdx pre.length).all (blockTest r k xs (pre++i::tail)) = true

theorem blocks_of_walk {tail} (w : Walk r k xs [] 0 tail) :
    DeterministicBlocks r k xs (0::tail) = true

theorem min3_of_laws (h : InterfaceLaws r) {p i j sc} (hr : r.rank k xs p i j = some sc) :
    i+3 ≤ j

theorem walk_size {p i tail} (w : Walk r k xs p i tail)
    (step3 : ∀ p i j sc, r.rank k xs p i j = some sc → i+3≤j) (hi : i≤xs.length) :
    i + 3*tail.length ≤ xs.length

theorem coarsen_exists {i j : Nat} (hij : i<j) (hj : j≤xs.length) :
    ∃ v, BlockRule.coarsen xs i j dir = some v

theorem walk_geometry {p i tail} (w : Walk r k xs p i tail) (hi : i≤xs.length) :
    (i::tail).IsChain (· < ·) ∧ (∀ a ∈ i::tail, a≤xs.length) ∧
    ∃ bs, (((i::tail).zip tail).mapM (fun edge => BlockRule.coarsen xs edge.1 edge.2 dir)) = some bs ∧ bs.length=tail.length

theorem rank_valid {cuts : List Nat} (hc : DeterministicBlocks r k xs cuts = true) :
    (cuts.zip cuts.tail).zipIdx.all (fun e => (r.rank k xs (cuts.take e.2).reverse e.1.1 e.1.2).isSome) = true

theorem lift_row {s : Stage P} {n : Nat} (g : Good n s) {j js}
    (w : Walk r k s.items [] 0 (j::js)) :
    ∃ (row : CutChain n) (up : Stage P), row.anchoredZero ∧ (∀ x ∈ row.marks,x∈s.raw) ∧
    s.ascend dir row.marks = some (0::j::js,up) ∧ Good n up ∧ up.raw=row.marks ∧ up.items.length=(j::js).length

theorem Fit.anch {n} {raw} {rows : List (CutChain n)} (f : Fit raw rows) :
    ∀ row ∈ rows,row.anchoredZero

theorem Fit.nest {n} {raw} {rows : List (CutChain n)} (f : Fit raw rows) :
    ∀ p ∈ rows.zip rows.tail,∀ j∈p.2.marks,j∈p.1.marks

theorem construct {n : Nat} (s : Stage P) (k : Nat) (g : Good n s) (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i, r.ends k xs [] i = [])
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3≤j) :
    Reach r dir n s k

theorem g3 {base : AltSeq P} (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i,r.ends k xs [] i = [])
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3≤j) :
    ∃ a : LocalCanonicalDecomp r dir base, ∀ b : LocalCanonicalDecomp r dir base, a.val.sameCuts b.val

theorem trace_of_realize {s top : Stage P} {rows lv} (hr : realize dir s rows = some (lv,top))
    (hrows : (lv.zipIdx k).all (okR r) = true)
    (htop : (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true) :
    Trace r dir k s rows

theorem pack_trace {n k} {s : Stage P} {cuts} (tr : Trace r dir k s cuts) (g : Good n s) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      rows.map CutChain.marks = cuts ∧ Fit s.raw rows ∧ realize dir s cuts = some (lv,top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      (List.range top.items.length).all (fun i => (r.ends (k+lv.length) top.items [] i).isEmpty) = true

theorem g2 {base : AltSeq P} (cuts : List (List Nat)) :
    (∃ t : LocalCanonicalDecomp r dir base,t.val.cuts = cuts) ↔ Trace r dir 0 (Stage.bottom base) cuts

theorem localSpec (extract : History P → AltSeq P) (hd : DeterministicRule r)
    (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i,r.ends k xs [] i = []) :
    Chan.Defs.Limits.CanonicalUniqueSpec r dir extract (fun _ t => IsLocalCanonical t = true)

```

### 文件 `Research/ChanExplore/Rules.lean`

```lean
theorem ranked_mem (r : BlockRule) {k p i j sc} {xs : List (Seg P)} (a : i<j) (b : j≤xs.length)
    (h : r.rank k xs p i j = some sc) : (j,sc) ∈ r.ends k xs p i

theorem det_at (r : BlockRule) (k : Nat) (xs : List (Seg P)) (p : List Nat) (i : Nat)
    (hu : ∀ j l, r.preferred k xs p i j = true → r.preferred k xs p i l = true → j=l)
    (hn : r.ends k xs p i ≠ []) :
    ((r.ends k xs p i).filter fun e => r.preferred k xs p i e.1).length=1

theorem pref_info (r : BlockRule) {k xs p i j} (h : r.preferred (P:=P) k xs p i j = true) :
    ∃ sc, r.rank k xs p i j = some sc ∧ i<j ∧ j≤xs.length ∧ ∀ e∈r.ends k xs p i, e.2≤sc

theorem nocap_det : DeterministicRule noCapRule

theorem badTop_empty {r : BlockRule} {b : AltSeq P} {i} (h : BadTop r b i) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp r dir b)

theorem win_fields {xs : List (Seg P)} {s j} {z : Center P} (h : Center.window? xs s j = some z) :
    xs.extract s j = z.cover ∧ s+3≤j ∧ j≤xs.length

theorem before_longer {xs : List (Seg P)} {s j l} {a b : Center P} {v}
    (ha : Center.window? xs s j = some a) (hb : Center.window? xs s l = some b)
    (hj : j<l) (hv : xs[j]? = some v) : a.extendsWith v

theorem class_zero {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j}
    (h : C xs p i j = some 0) :
    ∃ s, firstSeedFrom xs i = some s ∧
      ((j=s+9 ∧ (Center.window? xs s j).isSome) ∨
       (j<s+9 ∧ ∃ (z : Center A) (v : Seg A), Center.window? xs s j = some z ∧ xs[j]?=some v ∧ ¬ z.extendsWith v))

theorem zero_unique {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j l}
    (a : C xs p i j=some 0) (b : C xs p i l=some 0) : j=l

theorem class_bounds {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j v}
    (h : C xs p i j = some v) : i<j ∧ j≤xs.length

theorem upgraded_score {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j}
    (h : C xs p i j=some 1) :
    ∃ t, t≤j ∧ C xs p i t=some 1 ∧ carryScore CarryNineParams.default xs p i t=some 2

theorem score_info {A : Type u} [LinearOrder A] {xs : List (Seg A)} {p i j sc}
    (h : carryScore CarryNineParams.default xs p i j=some sc) :
    (C xs p i j=some 0 ∧ sc=0) ∨
    (C xs p i j=some 1 ∧ (sc=1 ∨ (sc=2 ∧ ∀ t<j, C xs p i t≠some 1)))

theorem carry_det : DeterministicRule D

theorem sameLevel_det (d : Nat) (sub : BlockRule.{u}) (hs : DeterministicRule sub) :
    DeterministicRule (sameLevelRule d sub)

theorem missing_S (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 noCapRule) d bS)

theorem missing_C (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp D d bC)

theorem missing_N (d : CoarseDirPolicy) : ¬ Nonempty (LocalCanonicalDecomp noCapRule d bN)

```

### 文件 `Research/ChanExplore/TopZero.lean`

```lean
def IsTopZeroCanonical (t : LevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) =>
    levels.zipIdx.all (fun entry =>
      DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) &&
      (r.ends levels.length top.items [] 0).isEmpty

abbrev TopZeroDecomp (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  CanonicalDecomp r dir base (fun t => IsTopZeroCanonical t = true)

theorem z1 (t : LevelTower r dir base) (h : IsLocalCanonical t = true) :
    IsTopZeroCanonical t = true

theorem z2 (a b : LevelTower r dir base)
    (ha : IsTopZeroCanonical a = true) (hb : IsTopZeroCanonical b = true) :
    a.sameCuts b

def MinThree (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat)
    (i j sc : Nat), r.rank k xs past i j = some sc → i+3 ≤ j

theorem z3 (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3 ≤ j) :
    ∃ a : TopZeroDecomp r dir base, ∀ b : TopZeroDecomp r dir base, a.val.sameCuts b.val

theorem carry_minThree : MinThree (carryNineRule CarryNineParams.default)

theorem nocap_minThree : MinThree noCapRule

theorem sameLevel_minThree (d : Nat) (sub : BlockRule.{u}) (hs : MinThree sub) :
    MinThree (sameLevelRule d sub)

abbrev TopZeroUnique (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  ∃ a : TopZeroDecomp r dir base, ∀ b : TopZeroDecomp r dir base, a.val.sameCuts b.val

theorem z4_carry_all : TopZeroUnique (carryNineRule CarryNineParams.default) dir base

theorem z4_nocap_all {A : Type} [LinearOrder A] {b : AltSeq A} :
    TopZeroUnique noCapRule dir b

theorem z4_sameLevel_carry_all (d : Nat) :
    TopZeroUnique (sameLevelRule d (carryNineRule CarryNineParams.default)) dir base

theorem z4_sameLevel_nocap_all {A : Type} [LinearOrder A] {b : AltSeq A} (d : Nat) :
    TopZeroUnique (sameLevelRule d noCapRule) dir b

theorem spec_topZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec r dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z4_carry (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem z4_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec noCapRule dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z4_sameLevel (extract : History P → AltSeq P) (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub) :
    CanonicalUniqueSpec (sameLevelRule d sub) dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z4_sameLevel_carry (extract : History P → AltSeq P) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem z4_sameLevel_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d noCapRule) dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z5 (old new : LevelTower r dir base)
    (ho : IsLocalCanonical old = true) (hn : IsTopZeroCanonical new = true) :
    old.sameCuts new

theorem z6_carry (dir : CoarseDirPolicy) :
    ∃ a : TopZeroDecomp (carryNineRule CarryNineParams.default) dir bC, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (carryNineRule CarryNineParams.default) dir bC, b.val.cuts = []

theorem z6_nocap (dir : CoarseDirPolicy) :
    ∃ a : TopZeroDecomp noCapRule dir bN, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp noCapRule dir bN, b.val.cuts = []

theorem z6_sameLevel (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ∃ a : TopZeroDecomp (sameLevelRule 0 sub) dir bS, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule 0 sub) dir bS, b.val.cuts = []

```

### 文件 `Research/ChanExplore/InterfaceLaws.lean`

```lean
def LawContracts (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
    (r.rank k xs past i j).isSome = true → i < j ∧ j ≤ xs.length

def LawSeeded (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
    (r.rank k xs past i j).isSome = true →
      i + 3 ≤ j ∧ (List.range (j - i - 2)).any (fun n => CanSeedCenter xs (i + n)) = true

def LawOrderInvariant (r : BlockRule.{u}) : Prop :=
  ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] (k : Nat) (xs : List (Seg A))
    (f : OrderEmb A B) (past : List Nat) (i j : Nat),
    r.rank k (xs.map (Seg.mapEmb f)) past i j = r.rank k xs past i j ∧
    r.confirmed k (xs.map (Seg.mapEmb f)) past i j = r.confirmed k xs past i j

def LawMirrorInvariant (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat),
    r.rank k (xs.map dualSeg) past i j = r.rank k xs past i j ∧
    r.confirmed k (xs.map dualSeg) past i j = r.confirmed k xs past i j

def LawStable (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs ys : List (Seg A)) (past : List Nat) (i j : Nat),
    r.confirmed k xs past i j = true → xs <+: ys →
      (r.rank k xs past i j).isSome = true ∧
      r.preferred k xs past i j = true ∧
      r.rank k ys past i j = r.rank k xs past i j ∧
      r.preferred k ys past i j = true ∧
      r.confirmed k ys past i j = true

theorem interfaceLaws_of_clauses {r : BlockRule.{u}}
    (hc : LawContracts r) (hs : LawSeeded r)
    (ho : LawOrderInvariant r) (hm : LawMirrorInvariant r) (hst : LawStable r) :
    InterfaceLaws r

theorem bar_ext {a b : Bar P} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) : a = b

theorem coreHull_ext {a b : CoreHull P} (hc : a.core = b.core) (hh : a.hull = b.hull) : a = b

theorem findSome?_congr {α β : Type _} (l : List α) (f g : α → Option β)
    (hfg : ∀ a ∈ l, f a = g a) : l.findSome? f = l.findSome? g

theorem canSeedCenter_of_window3 {xs : List (Seg P)} {i : Nat}
    (h : (Center.window? xs i (i + 3)).isSome = true) :
    CanSeedCenter xs i = true

theorem firstSeedFrom_info {xs : List (Seg P)} {start seed : Nat}
    (h : firstSeedFrom xs start = some seed) :
    start ≤ seed ∧ (Center.window? xs seed (seed + 3)).isSome = true ∧
      ∀ m, start ≤ m → m < seed → (Center.window? xs m (m + 3)).isSome = false

theorem carrySeed?_info {p : CarryNineParams} {xs : List (Seg P)} {start seed : Nat}
    (h : carrySeed? p xs start = some seed) :
    start ≤ seed ∧ (Center.window? xs seed (seed + 3)).isSome = true

theorem extract_prefix {α : Type _} {xs ys : List α} (h : xs <+: ys) {i j : Nat}
    (hj : j ≤ xs.length) : ys.extract i j = xs.extract i j

theorem take_prefix {α : Type _} {xs ys : List α} (h : xs <+: ys) {t : Nat}
    (ht : t ≤ xs.length) : ys.take t = xs.take t

theorem window?_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {i j : Nat}
    (hj : j ≤ xs.length) : Center.window? ys i j = Center.window? xs i j

theorem window?_le_len {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : i + 3 ≤ j ∧ j ≤ xs.length

theorem range_add_split (i a b : Nat) (hab : a ≤ b) :
    (List.range b).map (i + ·) =
      (List.range a).map (i + ·) ++ (List.range (b - a)).map ((i + a) + ·)

theorem firstSeedFrom_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {i seed : Nat}
    (hs : firstSeedFrom xs i = some seed) : firstSeedFrom ys i = some seed

theorem carrySeed?_prefix {p : CarryNineParams} {xs ys : List (Seg P)} (h : xs <+: ys)
    {start seed : Nat} (hs : carrySeed? p xs start = some seed) :
    carrySeed? p ys start = some seed

theorem coarsen_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {i j : Nat}
    (hj : j ≤ xs.length) (dir : CoarseDirPolicy) :
    BlockRule.coarsen ys i j dir = BlockRule.coarsen xs i j dir

theorem nineAt_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed : Nat}
    (hb : seed + 9 ≤ xs.length) : nineAt ys seed = nineAt xs seed

theorem earlyTimingPullback_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed j : Nat}
    (hj : j ≤ xs.length) : earlyTimingPullback ys seed j = earlyTimingPullback xs seed j

theorem emb_lt_iff (a b : A) : f.apply a < f.apply b ↔ a < b

theorem emb_max (a b : A) : f.apply (max a b) = max (f.apply a) (f.apply b)

theorem emb_min (a b : A) : f.apply (min a b) = min (f.apply a) (f.apply b)

theorem mapBarEmb_overlaps (a b : Bar A) :
    overlaps (mapBarEmb f a) (mapBarEmb f b) ↔ overlaps a b

theorem mapBarEmb_hullInterval (a : Bar A) (bs : List (Bar A)) :
    hullInterval (mapBarEmb f a) (bs.map (mapBarEmb f)) = mapBarEmb f (hullInterval a bs)

theorem mapBarEmb_overlapsList (a : Bar A) (bs : List (Bar A)) :
    overlapsList (mapBarEmb f a) (bs.map (mapBarEmb f)) ↔ overlapsList a bs

theorem mapSeg_seedBounds (a b c : Seg A) :
    seedBounds (a.mapEmb f) (b.mapEmb f) (c.mapEmb f) =
      (f.apply (seedBounds a b c).1, f.apply (seedBounds a b c).2)

theorem centerMapEmb_start (z : Center A) : (centerMapEmb f z).start = z.start

theorem centerMapEmb_core (z : Center A) :
    (centerMapEmb f z).core = mapBarEmb f z.core

theorem centerMapEmb_cover (z : Center A) :
    (centerMapEmb f z).cover = z.cover.map (Seg.mapEmb f)

theorem centerMapEmb_stop (z : Center A) :
    (centerMapEmb f z).stop = z.stop

theorem drop_map {α β : Type _} (g : α → β) (xs : List α) (n : Nat) :
    (xs.map g).drop n = (xs.drop n).map g

theorem take_map {α β : Type _} (g : α → β) (xs : List α) (n : Nat) :
    (xs.map g).take n = (xs.take n).map g

theorem extract_map {α β : Type _} (g : α → β) (xs : List α) (i j : Nat) :
    (xs.map g).extract i j = (xs.extract i j).map g

theorem window?_mapEmb (xs : List (Seg A)) (i j : Nat) :
    Center.window? (xs.map (Seg.mapEmb f)) i j =
      (Center.window? xs i j).map (centerMapEmb f)

theorem extRun_mapEmb (xs : List (Seg A)) (start : Nat) :
    extRun (xs.map (Seg.mapEmb f)) start = extRun xs start

theorem blockExtWithin_mapEmb (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map (Seg.mapEmb f)) = blockExtWithin bound xs

theorem firstSeedFrom_mapEmb (xs : List (Seg A)) (start : Nat) :
    firstSeedFrom (xs.map (Seg.mapEmb f)) start = firstSeedFrom xs start

theorem coarsen_mapEmb (xs : List (Seg A)) (i j : Nat) (dir : CoarseDirPolicy) :
    BlockRule.coarsen (xs.map (Seg.mapEmb f)) i j dir =
      (BlockRule.coarsen xs i j dir).map (Seg.mapEmb f)

theorem nineAt_mapEmb (xs : List (Seg A)) (i : Nat) :
    nineAt (xs.map (Seg.mapEmb f)) i = nineAt xs i

theorem zSegs_mapEmb (z : Center A) :
    (centerMapEmb f z).zSegs = z.zSegs.map (Seg.mapEmb f)

theorem zZone_mapEmb (z : Center A) :
    (centerMapEmb f z).zZone = coreHullMapEmb f z.zZone

theorem relPos_mapEmb (z1 z2 : Center A) :
    relPos (centerMapEmb f z1).zZone (centerMapEmb f z2).zZone = relPos z1.zZone z2.zZone

theorem expandsWith_mapEmb (z1 z2 : Center A) :
    expandsWith (centerMapEmb f z1) (centerMapEmb f z2) = expandsWith z1 z2

theorem hasExpansionAfter_mapEmb (xs : List (Seg A)) (z : Center A) (k : Nat) :
    hasExpansionAfter (xs.map (Seg.mapEmb f)) (centerMapEmb f z) k =
      hasExpansionAfter xs z k

theorem seg_mapEmb_inj : Function.Injective (Seg.mapEmb f)

theorem thirdShapeAt_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    (centerMapEmb f z).thirdShapeAt d (xs.map (Seg.mapEmb f)) k = z.thirdShapeAt d xs k

theorem firstShapeIndex?_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) :
    (centerMapEmb f z).firstShapeIndex? d (xs.map (Seg.mapEmb f)) = z.firstShapeIndex? d xs

theorem thirdAt_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    (centerMapEmb f z).thirdAt d (xs.map (Seg.mapEmb f)) k = z.thirdAt d xs k

theorem departureIndex?_mapEmb (z : Center A) (d : Dir) (xs : List (Seg A)) :
    (centerMapEmb f z).departureIndex? d (xs.map (Seg.mapEmb f)) = z.departureIndex? d xs

theorem firstBreakOrExpand?_mapEmb (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakOrExpand? (xs.map (Seg.mapEmb f)) seed req = firstBreakOrExpand? xs seed req

theorem firstOnlineBreakOrExpand?_mapEmb (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? (xs.map (Seg.mapEmb f)) seed req =
      firstOnlineBreakOrExpand? xs seed req

theorem earlyTimingPullback_mapEmb (xs : List (Seg A)) (seed j : Nat) :
    earlyTimingPullback (xs.map (Seg.mapEmb f)) seed j = earlyTimingPullback xs seed j

theorem carrySeed?_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (start : Nat) :
    carrySeed? p (xs.map (Seg.mapEmb f)) start = carrySeed? p xs start

theorem nineEnd?_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (seed : Nat) :
    nineEnd? p (xs.map (Seg.mapEmb f)) seed = nineEnd? p xs seed

theorem carryClass_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClass p (xs.map (Seg.mapEmb f)) past i j = carryClass p xs past i j

theorem atCarryCap_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (i j : Nat) :
    atCarryCap p (xs.map (Seg.mapEmb f)) i j = atCarryCap p xs i j

theorem carryScore_mapEmb (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryScore p (xs.map (Seg.mapEmb f)) past i j = carryScore p xs past i j

theorem completesUncapped_mapEmb (xs : List (Seg A)) (i j : Nat) :
    completesUncapped (xs.map (Seg.mapEmb f)) i j = completesUncapped xs i j

theorem dualBar_overlaps (a b : Bar A) :
    overlaps (dualBar a) (dualBar b) ↔ overlaps a b

theorem dual_min_eq (a b : A) :
    min (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.toDual (max a b)

theorem dual_max_eq (a b : A) :
    max (OrderDual.toDual a) (OrderDual.toDual b) = OrderDual.toDual (min a b)

theorem dualBar_hullInterval (a : Bar A) (bs : List (Bar A)) :
    hullInterval (dualBar a) (bs.map dualBar) = dualBar (hullInterval a bs)

theorem dualBar_overlapsList (a : Bar A) (bs : List (Bar A)) :
    overlapsList (dualBar a) (bs.map dualBar) ↔ overlapsList a bs

theorem dualSeg_seedBounds (a b c : Seg A) :
    seedBounds (dualSeg a) (dualSeg b) (dualSeg c) =
      (OrderDual.toDual (seedBounds a b c).2, OrderDual.toDual (seedBounds a b c).1)

theorem dual_start (z : Center A) : z.dual.start = z.start

theorem dual_core (z : Center A) : z.dual.core = dualBar z.core

theorem dual_cover (z : Center A) : z.dual.cover = z.cover.map dualSeg

theorem dual_stop (z : Center A) : z.dual.stop = z.stop

theorem window?_dual (xs : List (Seg A)) (i j : Nat) :
    Center.window? (xs.map dualSeg) i j = (Center.window? xs i j).map Center.dual

theorem extRun_dual (xs : List (Seg A)) (start : Nat) :
    extRun (xs.map dualSeg) start = extRun xs start

theorem blockExtWithin_dual (bound : Nat) (xs : List (Seg A)) :
    blockExtWithin bound (xs.map dualSeg) = blockExtWithin bound xs

theorem firstSeedFrom_dual (xs : List (Seg A)) (start : Nat) :
    firstSeedFrom (xs.map dualSeg) start = firstSeedFrom xs start

theorem coarsen_dual (xs : List (Seg A)) (i j : Nat) (dir : CoarseDirPolicy) :
    BlockRule.coarsen (xs.map dualSeg) i j dir =
      (BlockRule.coarsen xs i j dir).map dualSeg

theorem nineAt_dual (xs : List (Seg A)) (i : Nat) :
    nineAt (xs.map dualSeg) i = nineAt xs i

theorem dir_flip_inj (a b : Dir) : a.flip = b.flip ↔ a = b

theorem zSegs_dual (z : Center A) : z.dual.zSegs = z.zSegs.map dualSeg

theorem zZone_dual (z : Center A) : z.dual.zZone = dualCoreHull z.zZone

theorem expandsWith_dual (z1 z2 : Center A) :
    expandsWith z1.dual z2.dual = expandsWith z1 z2

theorem hasExpansionAfter_dual (xs : List (Seg A)) (z : Center A) (k : Nat) :
    hasExpansionAfter (xs.map dualSeg) z.dual k = hasExpansionAfter xs z k

theorem dualSeg_inj : Function.Injective (dualSeg (P := A))

theorem thirdShapeAt_dual (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    z.dual.thirdShapeAt d (xs.map dualSeg) k = z.thirdShapeAt d.flip xs k

theorem firstShapeIndex?_dual (z : Center A) (d : Dir) (xs : List (Seg A)) :
    z.dual.firstShapeIndex? d (xs.map dualSeg) = z.firstShapeIndex? d.flip xs

theorem thirdAt_dual (z : Center A) (d : Dir) (xs : List (Seg A)) (k : Nat) :
    z.dual.thirdAt d (xs.map dualSeg) k = z.thirdAt d.flip xs k

theorem departureIndex?_dual (z : Center A) (d : Dir) (xs : List (Seg A)) :
    z.dual.departureIndex? d (xs.map dualSeg) = z.departureIndex? d.flip xs

theorem departureIndex?_up_at_stop {z : Center A} {xs : List (Seg A)} {k : Nat}
    (h : z.departureIndex? .up xs = some k) :
    ∃ s, xs[z.stop]? = some s ∧ z.core.hi < s.range.lo

theorem departureIndex?_down_at_stop {z : Center A} {xs : List (Seg A)} {k : Nat}
    (h : z.departureIndex? .down xs = some k) :
    ∃ s, xs[z.stop]? = some s ∧ s.range.hi < z.core.lo

theorem departureIndex?_orElse_comm (z : Center A) (xs : List (Seg A)) :
    (z.departureIndex? .down xs <|> z.departureIndex? .up xs) =
      (z.departureIndex? .up xs <|> z.departureIndex? .down xs)

theorem firstBreakOrExpand?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakOrExpand? (xs.map dualSeg) seed req = firstBreakOrExpand? xs seed req

theorem firstOnlineBreakOrExpand?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? (xs.map dualSeg) seed req =
      firstOnlineBreakOrExpand? xs seed req

theorem earlyTimingPullback_dual (xs : List (Seg A)) (seed j : Nat) :
    earlyTimingPullback (xs.map dualSeg) seed j = earlyTimingPullback xs seed j

theorem carrySeed?_dual (p : CarryNineParams) (xs : List (Seg A)) (start : Nat) :
    carrySeed? p (xs.map dualSeg) start = carrySeed? p xs start

theorem nineEnd?_dual (p : CarryNineParams) (xs : List (Seg A)) (seed : Nat) :
    nineEnd? p (xs.map dualSeg) seed = nineEnd? p xs seed

theorem carryClass_dual (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryClass p (xs.map dualSeg) past i j = carryClass p xs past i j

theorem atCarryCap_dual (p : CarryNineParams) (xs : List (Seg A)) (i j : Nat) :
    atCarryCap p (xs.map dualSeg) i j = atCarryCap p xs i j

theorem carryScore_dual (p : CarryNineParams) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    carryScore p (xs.map dualSeg) past i j = carryScore p xs past i j

theorem completesUncapped_dual (xs : List (Seg A)) (i j : Nat) :
    completesUncapped (xs.map dualSeg) i j = completesUncapped xs i j

theorem carryNine_contracts (p : CarryNineParams) : LawContracts (carryNineRule p)

theorem carryNine_seeded (p : CarryNineParams) : LawSeeded (carryNineRule p)

theorem carryNine_orderInvariant (p : CarryNineParams) : LawOrderInvariant (carryNineRule p)

theorem carryNine_mirrorInvariant (p : CarryNineParams) : LawMirrorInvariant (carryNineRule p)

theorem carryScore_le_two {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : carryScore p xs past i j = some sc) : sc ≤ 2

theorem carryClass_eq_one_prefix {A : Type u} [LinearOrder A] {p : CarryNineParams}
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {past : List Nat} {i seed t : Nat}
    (hs : carrySeed? p xs (carryStart p i) = some seed) (ht : t ≤ xs.length) :
    carryClass p ys past i t = some 1 ↔ carryClass p xs past i t = some 1

theorem carryNine_stable (p : CarryNineParams) : LawStable (carryNineRule p)

theorem carryNine_interfaceLaws (p : CarryNineParams) : InterfaceLaws (carryNineRule p)

theorem carryNine_default_interfaceLaws :
    InterfaceLaws (carryNineRule CarryNineParams.default)

theorem nocap_contracts : LawContracts noCapRule

theorem nocap_seeded : LawSeeded noCapRule

theorem nocap_orderInvariant : LawOrderInvariant noCapRule

theorem nocap_mirrorInvariant : LawMirrorInvariant noCapRule

theorem firstOnlineBreakOrExpand?_prefix {A : Type} [LinearOrder A]
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {seed : Nat} {req : Bool} {v : Nat × Bool}
    (hv : firstOnlineBreakOrExpand? xs seed req = some v) :
    firstOnlineBreakOrExpand? ys seed req = some v

theorem nocap_score_zero {A : Type} [LinearOrder A] {k : Nat} {xs : List (Seg A)}
    {past : List Nat} {i j sc : Nat} (h : noCapRule.rank k xs past i j = some sc) : sc = 0

theorem nocap_stable : LawStable noCapRule

theorem nocap_interfaceLaws : InterfaceLaws noCapRule

theorem sameLevel_contracts (d : Nat) (sub : BlockRule.{u}) (hsub : LawContracts sub) :
    LawContracts (sameLevelRule d sub)

theorem sameLevel_seeded (d : Nat) (sub : BlockRule.{u}) (hsub : LawSeeded sub) :
    LawSeeded (sameLevelRule d sub)

theorem sameLevel_orderInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawOrderInvariant sub) :
    LawOrderInvariant (sameLevelRule d sub)

theorem sameLevel_mirrorInvariant (d : Nat) (sub : BlockRule.{u}) (hsub : LawMirrorInvariant sub) :
    LawMirrorInvariant (sameLevelRule d sub)

theorem sameLevel_stable (d : Nat) (sub : BlockRule.{u}) (hsub : LawStable sub) :
    LawStable (sameLevelRule d sub)

theorem sameLevel_interfaceLaws (d : Nat) (sub : BlockRule.{u}) (hsub : InterfaceLaws sub) :
    InterfaceLaws (sameLevelRule d sub)

theorem sameLevel_zero_interfaceLaws (sub : BlockRule.{u}) :
    InterfaceLaws (sameLevelRule 0 sub)

theorem sameLevel_carry_interfaceLaws (d : Nat) (p : CarryNineParams) :
    InterfaceLaws (sameLevelRule d (carryNineRule p))

theorem sameLevel_nocap_interfaceLaws (d : Nat) :
    InterfaceLaws (sameLevelRule d noCapRule)

```

### 文件 `Research/ChanExplore/LowerBound.lean`

```lean
theorem cutChain_eq_of_marks {n : Nat} {a b : CutChain n} (h : a.marks = b.marks) : a = b

theorem nestedCuts_eq_of_map_marks {n : Nat} {a b : NestedCuts n}
    (h : a.rows.map CutChain.marks = b.rows.map CutChain.marks) : a = b

theorem levelTower_eq_of_sameCuts {a b : LevelTower r dir base} (h : a.sameCuts b) : a = b

theorem topZeroDecomp_eq_of_sameCuts {a b : TopZeroDecomp r dir base}
    (h : a.val.sameCuts b.val) : a = b

theorem validDecomp_of_topZero (t : LevelTower r dir base) (h : IsTopZeroCanonical t = true) :
    ValidDecomp t = true

theorem validDecomp_emptyTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    ValidDecomp (emptyTower r dir base) = true

theorem canonicalUniqueSpec_trivial_empty (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : History P → AltSeq P) :
    CanonicalUniqueSpec r dir extract (fun _ t => t.cuts = [])

def TopZeroExhaust (t : LevelTower r dir base) : Prop :=
  match t.stages? with
  | none => False
  | some (levels, top) => r.ends levels.length top.items [] 0 = []

def LayerExhaustive (t : LevelTower r dir base) : Prop :=
  match t.stages? with
  | none => False
  | some (levels, top) =>
    (∀ entry ∈ levels.zipIdx,
      match entry.1.2.reverse with
      | [] => False
      | last :: past => r.ends entry.2 entry.1.1.items past last = []) ∧
    r.ends levels.length top.items [] 0 = []

def CanonicalUniqueSpec_TopProgress (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t → TopZeroExhaust t) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

def CanonicalUniqueSpec_LayerExhaust (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t → LayerExhaustive t) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

def CanonicalUniqueSpec_ImplTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t → IsTopZeroCanonical t = true) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

def CanonicalUniqueSpec_IffTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  InterfaceLaws rule →
    (∀ h t, canonical h t ↔ IsTopZeroCanonical t = true) ∧
    (∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

def CanonicalUniqueSpec_FixedTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) : Prop :=
  InterfaceLaws rule →
    ∀ h, ∃ a : TopZeroDecomp rule dir (extractBase h),
      ∀ b : TopZeroDecomp rule dir (extractBase h), a.val.sameCuts b.val

theorem last_ends_empty_of_deterministicBlocks {k : Nat} {xs : List (Seg P)} {marks : List Nat}
    (h : DeterministicBlocks r k xs marks = true) :
    match marks.reverse with
    | [] => False
    | last :: past => r.ends k xs past last = []

theorem layerExhaustive_of_topZero (t : LevelTower r dir base)
    (h : IsTopZeroCanonical t = true) : LayerExhaustive t

theorem topZeroExhaust_of_layerExhaustive (t : LevelTower r dir base)
    (h : LayerExhaustive t) : TopZeroExhaust t

theorem topZeroExhaust_of_topZero (t : LevelTower r dir base)
    (h : IsTopZeroCanonical t = true) : TopZeroExhaust t

theorem spec_implTopZero_iff_iffTopZero (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) :
    CanonicalUniqueSpec_ImplTopZero rule dir extractBase canonical ↔
      CanonicalUniqueSpec_IffTopZero rule dir extractBase canonical

theorem spec_iffTopZero_iff_fixed (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    CanonicalUniqueSpec_IffTopZero rule dir extractBase (fun _ t => IsTopZeroCanonical t = true) ↔
      CanonicalUniqueSpec_FixedTopZero rule dir extractBase

theorem spec_layerExhaust_of_implTopZero {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (h : CanonicalUniqueSpec_ImplTopZero rule dir extractBase canonical) :
    CanonicalUniqueSpec_LayerExhaust rule dir extractBase canonical

theorem spec_topProgress_of_layerExhaust {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (h : CanonicalUniqueSpec_LayerExhaust rule dir extractBase canonical) :
    CanonicalUniqueSpec_TopProgress rule dir extractBase canonical

theorem spec_current_of_topProgress {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (h : CanonicalUniqueSpec_TopProgress rule dir extractBase canonical) :
    CanonicalUniqueSpec rule dir extractBase canonical

theorem topZero_satisfies_fixed (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_FixedTopZero r dir extract

theorem topZero_satisfies_iffTopZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_IffTopZero r dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem topZero_satisfies_implTopZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_ImplTopZero r dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem topZero_satisfies_layerExhaust (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_LayerExhaust r dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem topZero_satisfies_topProgress (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec_TopProgress r dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem unique_of_implTopZero {canonical : LevelTower r dir base → Prop}
    (himpl : ∀ t, canonical t → IsTopZeroCanonical t = true)
    (a b : CanonicalDecomp r dir base canonical) :
    a.val.sameCuts b.val ∧ a = b

theorem carry_satisfies_all_five (extract : History P → AltSeq P) :
    CanonicalUniqueSpec_FixedTopZero (carryNineRule CarryNineParams.default) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem nocap_satisfies_all_five {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec_FixedTopZero noCapRule dir extract ∧
    CanonicalUniqueSpec_IffTopZero noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress noCapRule dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem sameLevel_carry_satisfies_all_five (extract : History P → AltSeq P) (d : Nat) :
    CanonicalUniqueSpec_FixedTopZero (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem sameLevel_nocap_satisfies_all_five {A : Type} [LinearOrder A]
    (extract : History A → AltSeq A) (d : Nat) :
    CanonicalUniqueSpec_FixedTopZero (sameLevelRule d noCapRule) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (sameLevelRule d noCapRule) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem trivial_empty_excluded_of_ends {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History P → AltSeq P}
    (hlaws : InterfaceLaws rule) (h0 : History P)
    (hnonempty : rule.ends 0 (extract h0).items [] 0 ≠ []) :
    ¬ CanonicalUniqueSpec_TopProgress rule dir extract (fun _ t => t.cuts = [])

def bPos : AltSeq Nat := ⟨prices [0, 2, 0, 1, 0, 3, 2], by decide +kernel⟩

theorem bPos_ends_nonempty_carry :
    (carryNineRule CarryNineParams.default).ends 0 bPos.items [] 0 ≠ []

theorem bPos_ends_nonempty_nocap :
    noCapRule.ends 0 bPos.items [] 0 ≠ []

theorem bPos_ends_nonempty_sameLevel0 (sub : BlockRule.{0}) :
    (sameLevelRule 0 sub).ends 0 bPos.items [] 0 ≠ []

theorem trivial_empty_excluded_carry (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec_TopProgress (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (carryNineRule CarryNineParams.default) dir extractPos
      (fun _ t => t.cuts = [])

theorem trivial_empty_excluded_nocap (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec_TopProgress noCapRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust noCapRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero noCapRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_IffTopZero noCapRule dir extractPos (fun _ t => t.cuts = [])

theorem trivial_empty_excluded_sameLevel0 (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ CanonicalUniqueSpec_TopProgress (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (sameLevelRule 0 sub) dir extractPos (fun _ t => t.cuts = [])

theorem fixedTopZero_unique_nonempty_of_ends {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extract : History P → AltSeq P}
    (hspec : CanonicalUniqueSpec_FixedTopZero rule dir extract)
    (hlaws : InterfaceLaws rule) (h0 : History P)
    (hnonempty : rule.ends 0 (extract h0).items [] 0 ≠ []) :
    ∃ a : TopZeroDecomp rule dir (extract h0),
      a.val.cuts ≠ [] ∧ ∀ b : TopZeroDecomp rule dir (extract h0), a.val.sameCuts b.val

theorem trivial_empty_iff_topZero_on_emptyBase (r : BlockRule.{0}) (dir : CoarseDirPolicy)
    (t : LevelTower r dir emptyBase) :
    t.cuts = [] ↔ IsTopZeroCanonical t = true

def b6 : AltSeq Nat := ⟨prices [0, 2, 0, 2, 0, 2, 0], by decide +kernel⟩

theorem sep_topProgress_allows_oneBlock :
    CanonicalUniqueSpec_TopProgress (sameLevelRule 0 noCapRule) .firstSegment extractB6
      (fun _ t => t.cuts = [[0, 3]])

theorem sep_layerExhaust_rejects_oneBlock :
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule 0 noCapRule) .firstSegment extractB6
      (fun _ t => t.cuts = [[0, 3]])

def bNonPref : AltSeq Nat := ⟨prices [0, 4, 2, 5, 3, 6, 5, 7, 5], by decide +kernel⟩

theorem bNonPref_ends_check :
    D.ends 0 bNonPref.items [] 0 = [(5, 0), (8, 2)] ∧
    D.ends 0 bNonPref.items [0] 5 = [] ∧
    ValidDecomp tNP5 = true ∧
    IsTopZeroCanonical tNP5 = false

theorem sep_layerExhaust_allows_nonPref :
    CanonicalUniqueSpec_LayerExhaust D .firstSegment extractNonPref
      (fun _ t => t.cuts = [[0, 5]])

theorem sep_implTopZero_rejects_nonPref :
    ¬ CanonicalUniqueSpec_ImplTopZero D .firstSegment extractNonPref
      (fun _ t => t.cuts = [[0, 5]])

theorem localCanonical_satisfies_lowerBounds_1_2_3 (t : LevelTower r dir base)
    (h : IsLocalCanonical t = true) :
    IsTopZeroCanonical t = true ∧ LayerExhaustive t ∧ TopZeroExhaust t

theorem localCanonical_not_iff_topZero :
    (IsTopZeroCanonical (emptyTower D .firstSegment bC) = true ∧
      IsLocalCanonical (emptyTower D .firstSegment bC) = false) ∧
    (IsTopZeroCanonical (emptyTower noCapRule .firstSegment bN) = true ∧
      IsLocalCanonical (emptyTower noCapRule .firstSegment bN) = false) ∧
    (IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bS) = true ∧
      IsLocalCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bS) = false)

theorem localCanonical_fails_specs_carry (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero D dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true)

theorem localCanonical_fails_specs_nocap (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero noCapRule dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true)

theorem localCanonical_fails_specs_sameLevel0 (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ CanonicalUniqueSpec (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (sameLevelRule 0 sub) dir (fun _ => bS) (fun _ t => IsLocalCanonical t = true)

```

### 文件 `Research/ChanExplore/ExistenceSummary.lean`

```lean
theorem carry_minThree_param (p : CarryNineParams) : MinThree (carryNineRule p)

theorem carry_det_param (p : CarryNineParams) : DeterministicRule (carryNineRule p)

theorem z4_carry_param_all (p : CarryNineParams) :
    TopZeroUnique (carryNineRule p) dir base

theorem z4_sameLevel_carry_param_all (d : Nat) (p : CarryNineParams) :
    TopZeroUnique (sameLevelRule d (carryNineRule p)) dir base

theorem missing_S_any (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 sub) dir bS)

theorem sameLevel_succ_empty_carry (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) D) dir bC) ∧
    ∃ a : TopZeroDecomp (sameLevelRule (d + 1) D) dir bC, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule (d + 1) D) dir bC, b.val.cuts = []

theorem sameLevel_succ_empty_nocap (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) noCapRule) dir bN) ∧
    ∃ a : TopZeroDecomp (sameLevelRule (d + 1) noCapRule) dir bN, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule (d + 1) noCapRule) dir bN, b.val.cuts = []

theorem sameLevel0_nonempty_is_old (sub : BlockRule.{u}) (t : LevelTower (sameLevelRule 0 sub) dir base)
    (hnew : IsTopZeroCanonical t = true) (hne : t.cuts ≠ []) :
    IsLocalCanonical t = true

theorem sameLevel0_no_nonempty_recovered (sub : BlockRule.{u})
    (hnoOld : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 sub) dir base))
    (t : TopZeroDecomp (sameLevelRule 0 sub) dir base) : t.val.cuts = []

theorem no_old_of_new_not_old (t : LevelTower r dir base)
    (hnew : IsTopZeroCanonical t = true) (hnotold : IsLocalCanonical t = false) :
    ¬ Nonempty (LocalCanonicalDecomp r dir base)

def bS1C : AltSeq Nat := ⟨prices [13,17,14,27,18,20,0,1,0,10,6,15,1,2], by decide +kernel⟩

def bS1N : AltSeq Nat := ⟨prices [40,50,42,48,32,36,33,35,24,29,25,28,16,20,17,27,8,12], by decide +kernel⟩

def bC22 : AltSeq Nat := ⟨prices [18,14,16,1,10,7,19,18,19,3,6,3,9,8,15,12,19,18,19,16,18,12,15], by decide +kernel⟩

def bN28 : AltSeq Nat := ⟨prices [7,14,11,13,12,19,14,17,3,16,11,12,2,15,5,8,4,6,1,4,1,12,4,19,9,12,10,15,14], by decide +kernel⟩

theorem recovered_S1C :
    bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 1 D) .firstSegment bS1C) ∧
    ValidDecomp tS1C = true ∧ IsTopZeroCanonical tS1C = true ∧ tS1C.cuts = [[0,3,6,9,12]]

theorem recovered_S1N :
    bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 1 noCapRule) .firstSegment bS1N) ∧
    ValidDecomp tS1N = true ∧ IsTopZeroCanonical tS1N = true ∧ tS1N.cuts = [[0,4,8,12,16]]

theorem recovered_C22 :
    bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp D .firstSegment bC22) ∧
    ValidDecomp tC22 = true ∧ IsTopZeroCanonical tC22 = true ∧ tC22.cuts = [[0,3,6,9,12,16,21]]

theorem recovered_N28 :
    bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp noCapRule .firstSegment bN28) ∧
    ValidDecomp tN28 = true ∧ IsTopZeroCanonical tN28 = true ∧ tN28.cuts = [[0,5,10,14,18,23,27]]

theorem pos_checks_carry :
    IsTopZeroCanonical (emptyTower D .firstSegment bPos) = false ∧
    ValidDecomp tPosC = true ∧ IsLocalCanonical tPosC = true ∧ IsTopZeroCanonical tPosC = true ∧
    ∀ a : TopZeroDecomp D .firstSegment bPos, a.val.cuts = [[0, 5]]

theorem pos_checks_nocap :
    IsTopZeroCanonical (emptyTower noCapRule .firstSegment bPos) = false ∧
    ValidDecomp tPosN = true ∧ IsLocalCanonical tPosN = true ∧ IsTopZeroCanonical tPosN = true ∧
    ∀ a : TopZeroDecomp noCapRule .firstSegment bPos, a.val.cuts = [[0, 5]]

theorem pos_checks_sameLevel :
    IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false ∧
    ValidDecomp tPosS = true ∧ IsLocalCanonical tPosS = true ∧ IsTopZeroCanonical tPosS = true ∧
    ∀ a : TopZeroDecomp (sameLevelRule 0 noCapRule) .firstSegment bPos, a.val.cuts = [[0, 3]]

theorem ends1_witnesses_proved :
    D.ends 0 bC.items [] 0 = [] ∧ D.ends 0 bC.items [] 1 = [(6, 0)] ∧
    noCapRule.ends 0 bN.items [] 0 = [] ∧ noCapRule.ends 0 bN.items [] 1 = [(6, 0)] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 = [(4, 0)] ∧
    (sameLevelRule 0 D).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 D).ends 0 bS.items [] 1 = [(4, 0)]

def sameLevelAbsorbLeadRule (atDepth : Nat) (sub : BlockRule.{u}) : BlockRule.{u} where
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

theorem ruleSide_bS_candidates_eval :
    firstSeedFrom bS.items 0 = some 1 ∧
    (Center.window? bS.items 0 3).isSome = false ∧
    (Center.window? bS.items 1 4).isSome = true ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 0 = [] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 = [(4, 0)] ∧
    (sameLevelAbsorbLeadRule 0 noCapRule).ends 0 bS.items [] 0 = [(4, 0)] ∧
    ValidDecomp tBS04 = true ∧
    IsLocalCanonical tBS04 = true ∧
    IsTopZeroCanonical tBS04 = true

theorem ruleSide_absorbLead_depth1_missing_old (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelAbsorbLeadRule 1 D) dir bC)

theorem carry_param_satisfies_all_five (p : CarryNineParams) (extract : History P → AltSeq P) :
    CanonicalUniqueSpec_FixedTopZero (carryNineRule p) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (carryNineRule p) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (carryNineRule p) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (carryNineRule p) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (carryNineRule p) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem sameLevel_carry_param_satisfies_all_five (d : Nat) (p : CarryNineParams)
    (extract : History P → AltSeq P) :
    CanonicalUniqueSpec_FixedTopZero (sameLevelRule d (carryNineRule p)) dir extract ∧
    CanonicalUniqueSpec_IffTopZero (sameLevelRule d (carryNineRule p)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_ImplTopZero (sameLevelRule d (carryNineRule p)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_LayerExhaust (sameLevelRule d (carryNineRule p)) dir extract
      (fun _ t => IsTopZeroCanonical t = true) ∧
    CanonicalUniqueSpec_TopProgress (sameLevelRule d (carryNineRule p)) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem closed_unique_from_fixed_carry (p : CarryNineParams) (extract : History P → AltSeq P)
    (h : History P) :
    ∃ a : TopZeroDecomp (carryNineRule p) dir (extract h),
      ∀ b : TopZeroDecomp (carryNineRule p) dir (extract h), a = b

theorem closed_unique_from_fixed_nocap {A : Type} [LinearOrder A]
    (extract : History A → AltSeq A) (h : History A) :
    ∃ a : TopZeroDecomp noCapRule dir (extract h),
      ∀ b : TopZeroDecomp noCapRule dir (extract h), a = b

theorem closed_unique_from_fixed_sameLevel_carry (d : Nat) (p : CarryNineParams)
    (extract : History P → AltSeq P) (h : History P) :
    ∃ a : TopZeroDecomp (sameLevelRule d (carryNineRule p)) dir (extract h),
      ∀ b : TopZeroDecomp (sameLevelRule d (carryNineRule p)) dir (extract h), a = b

theorem closed_unique_from_fixed_sameLevel_nocap {A : Type} [LinearOrder A]
    (d : Nat) (extract : History A → AltSeq A) (h : History A) :
    ∃ a : TopZeroDecomp (sameLevelRule d noCapRule) dir (extract h),
      ∀ b : TopZeroDecomp (sameLevelRule d noCapRule) dir (extract h), a = b

theorem localCanonical_fails_specs_sameLevel_succ_carry (d : Nat) (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec (sameLevelRule (d + 1) D) dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress (sameLevelRule (d + 1) D) dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule (d + 1) D) dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (sameLevelRule (d + 1) D) dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (sameLevelRule (d + 1) D) dir (fun _ => bC) (fun _ t => IsLocalCanonical t = true)

theorem localCanonical_fails_specs_sameLevel_succ_nocap (d : Nat) (dir : CoarseDirPolicy) :
    ¬ CanonicalUniqueSpec (sameLevelRule (d + 1) noCapRule) dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_TopProgress (sameLevelRule (d + 1) noCapRule) dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_LayerExhaust (sameLevelRule (d + 1) noCapRule) dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero (sameLevelRule (d + 1) noCapRule) dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true) ∧
    ¬ CanonicalUniqueSpec_IffTopZero (sameLevelRule (d + 1) noCapRule) dir (fun _ => bN) (fun _ t => IsLocalCanonical t = true)

theorem old_local_exists_carry_seeded_searchLead (p : CarryNineParams)
    (htim : p.timing = .seeded) (hlead : p.searchLead = true) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir base,
      ∀ b : LocalCanonicalDecomp (carryNineRule p) dir base, a.val.sameCuts b.val

theorem missing_carry_seeded_noLead (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp
      (carryNineRule ⟨.seeded, .afterNine, .mayIncludeFirst, false⟩) dir bS)

def CanonicalUniqueSpec_ImplTopZero_Outer (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
  (∀ h t, canonical h t → IsTopZeroCanonical t = true) ∧
  (InterfaceLaws rule →
    ∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val)

theorem spec_implTopZero_outer_iff_inner {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    {canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop}
    (hlaws : InterfaceLaws rule) :
    CanonicalUniqueSpec_ImplTopZero_Outer rule dir extractBase canonical ↔
      CanonicalUniqueSpec_ImplTopZero rule dir extractBase canonical

def badNoLawsRule : BlockRule.{0} where
  rank _ xs _ i j := if i < j && j ≤ xs.length then some 0 else none
  confirmed _ _ _ _ _ := false

theorem badNoLawsRule_not_interfaceLaws : ¬ InterfaceLaws badNoLawsRule

theorem badNoLawsRule_inner_vacuous_vs_outer_rejects (dir : CoarseDirPolicy) :
    CanonicalUniqueSpec_ImplTopZero badNoLawsRule dir extractPos (fun _ t => t.cuts = []) ∧
    ¬ CanonicalUniqueSpec_ImplTopZero_Outer badNoLawsRule dir extractPos (fun _ t => t.cuts = [])

```

---

## 四、C 项受影响声明清单

### 试验环境与方法

在独立副本 `/Volumes/AgentStorage/fm/tmp/fm-pre-2475-tower/swap-experiment/` 中仅拷贝 `src/Chan.lean` 与 `src/Chan/`（不复制 `.lake`，不重编 Mathlib，不触碰主工作副本 `src/Chan/Defs`），仅将 `Chan/Defs/Level/Canonical.lean` 第 39 至 40 行替换为 `(r.ends levels.length top.items [] 0).isEmpty`（完整补丁见 `swap-experiment/SWAP.diff.txt`）。使用 `swap-experiment/build_chan_all.py` 按导入拓扑序单核串行编译全部 39 个 `Chan` 模块（`LEAN_PATH` 仅包含草稿产物目录与只读 Mathlib 包缓存，不复用任何预编译 `Chan` `.olean`），随后运行 `swap-experiment/AuditSwap.lean` 载入全部 39 个模块（共 3,934 个常量），照 `EnvGates.lean` 的 `FM-lock-v3` 编码重算全部锁定声明的 SHA-256，并与主干 `src/statement-lock.json`（共 3,424 条）逐条对拍。按要求未跑七步门禁。

### 编译结果

- `Chan` 全部 **39 个模块**（包括 `Chan.lean`、36 个原 `Chan/` 模块及新增的 `Chan.Audit.Separation.CenterChoice` 与 `Chan.Proofs.Fm10bExpandBranch`）全部编译通过：**39/39 OK，0 报错，0 警告**，串行耗时 31.48 秒（完整日志见 `logs/swap-chan-build.log`）。

### 语句锁变更清单（按声明全名列）

1. **仅替换 `IsLocalCanonical` 定义体（本项要求试验，日志 `logs/swap-lock-diff.log`）**：
   - 全仓 `statement-lock.json` 共 3,424 条锁定声明（含 3,414 条 `Chan.*` 与 10 条 `_private.Chan.*`），全部精确对拍无报错：
     - 未变条目：3,423 条
     - 消失条目：0 条
     - 新增条目：0 条
     - **语句锁变更条目（共 1 条）**：
       - `Chan.Defs.Level.IsLocalCanonical`（模块 `Chan.Defs.Level.Canonical`）
         - 原 `FM-lock-v3` 哈希：`3be646b61d05c043a36699d0a1e181c1b80069b06a94f430421f367e7f1bd186`
         - 新 `FM-lock-v3` 哈希：`12dc193918fd10b894ba8fa57a27b99e0fbff37a671e8eb5fffd591f17695333`
   - 说明：`FM-lock-v3` 对普通 `def` 编码其名称、宇宙参数数、类型及未展开外部常量的定义体表达式；对 `theorem` 仅编码名称、宇宙参数数与类型。因此 `IsCanonical`、`LocalCanonicalDecomp`（仅以常量名引用 `IsLocalCanonical` / `IsCanonical`）与 `isLocalCanonical_eq_of_sameCuts`（定理，类型未变）的语句锁哈希均未改变，但前两者的外延语义已随 `IsLocalCanonical` 改变。

2. **附加实测：同时采纳 A4 推荐写法四B（一并修改 `CanonicalUniqueSpec`，日志 `logs/swap-with-spec-lock-diff.log`）**：
   - 重编 `Chan.Defs.Limits.Liveness` 与下游 `Chan.Hypotheses.Dynamics` 零报错零警告；全仓 3,424 条锁中 3,422 条精确不变，0 条消失，0 条新增，**语句锁变更条目恰好为 2 条**：
     - `Chan.Defs.Level.IsLocalCanonical`（`3be646b6...` 变为 `12dc1939...`）
     - `Chan.Defs.Limits.CanonicalUniqueSpec`（`7fc9852a...` 变为 `51b6cceb...`）

### 全包引用者逐个核对

对 `Chan` 全部 39 个模块（3,934 常量）作常量反向传递闭包扫描（`logs/swap-lock-diff.log`），并辅以全 `src/` 文本检索（覆盖 `ChanTest`、`ChanDyn`、`ChanChallenge`、主干 `ChanExplore`）：

| 声明全名 | 所在文件与行号 | 与 `IsLocalCanonical` 的关系 | 是否依赖旧顶层全起点条款 | 替换后编译与语义影响 | 需要怎么改 |
|---|---|---|---|---|---|
| `Chan.Defs.Level.IsLocalCanonical` | `Chan/Defs/Level/Canonical.lean:33` | 根定义 | 是（定义该条款本身） | 语句锁变化；布尔外延放宽，接受起点 0 无块尾但非零起点有块尾的塔顶 | 在后续 `decl` 票中将定义体末两行改为 `(r.ends levels.length top.items [] 0).isEmpty`；同步核对文档串（文档串已写「最高层也不能再从起点成块」，与新定义一致，可补充说明允许顶层非零起点有未归属块） |
| `Chan.Defs.Level.isLocalCanonical_eq_of_sameCuts` | `Chan/Defs/Level/Canonical.lean:43` | 直接引用 | 否（证明只展开 `IsLocalCanonical` 与 `LevelTower.stages?` 并以 `sameCuts` 改写） | 原证明直接通过，零警告，语句锁不变 | 无需改代码 |
| `Chan.Defs.Level.IsCanonical` | `Chan/Defs/Level/Canonical.lean:54` | 直接引用（`abbrev` 别名） | 否 | 编译通过，语句锁不变；外延语义同步切换为只查起点 0 | 无需改代码（在 `decl` 票说明外延变更） |
| `Chan.Defs.Level.LocalCanonicalDecomp` | `Chan/Defs/Level/Canonical.lean:100` | 间接引用（经 `IsCanonical` 传入 `CanonicalDecomp`） | 否 | 编译通过，语句锁不变；子类型元素增多（允许旧无塔输入恢复出的空塔与顶层留白非空塔） | 无需改代码（在 `decl` 票说明外延变更） |
| `Chan.Defs.Limits.CanonicalUniqueSpec` | `Chan/Defs/Limits/Liveness.lean:51` | 无依赖（独立根；仅引用 `CanonicalDecomp` 与 `InterfaceLaws`） | 否；在 `Chan` 全 39 模块中引用者数为 **0** | 编译通过；仅改 `IsLocalCanonical` 时语句锁不变 | 按 A4 建议在 `decl` 票中移除自由参数 `canonical` 并改为绑定 `LocalCanonicalDecomp` |
| 主干 `ChanTest` / `ChanDyn` / `ChanChallenge` / `ChanExplore` | `src/{ChanTest,ChanDyn,ChanChallenge,ChanExplore}/` | 0 引用（文本检索与常量扫描均零命中） | 否 | 无影响 | 无需改动 |

**范围外研究探索文件（不属主干 `Chan`）的受影响说明**：
本目录预研文件 `Research/ChanExplore/Greedy.lean` 与 `Research/ChanExplore/Rules.lean` 继承自旧定义预研，显式依赖顶层全起点条款：
- `Greedy.lean` 中的 `run_of_canonical`（`:194`）、`g3`（`:396`）、`g2`（`:463`、`:474`）在替换为只查起点 0 后会因顶层合取项类型改变而报类型不合（且 `g2` 对全起点 `Trace` 的左推右变为假命题）；其中切点唯一性与存在唯一性结论已由 `TopZero.lean` 的 `z2`、`z3`、`z4_*` 直接替代。
- `Rules.lean` 中的 `badTop_empty`（`:81`）与 `missing_S/C/N`（`:272-277`）是对旧定义的反例定理，替换后命题本身不再成立（已被 `TopZero.lean` 的 `z6_*` 取代）。

---

## 五、D 项状态表

`Chan.Defs.Level.InterfaceLaws`（`Chan/Defs/Level/Rule.lean:74-107`）由 `checkStageInterfaceLaws` 中的五条逐点律组成：`contracts`、`seeded`、`orderInvariant`、`mirrorInvariant`、`stable`，全部量化于一般段列 `xs ys : List (Seg A)`（不以方向交替或共端为前提）。在 `Research/ChanExplore/InterfaceLaws.lean` 中，三条现行规则的全部五项接口律均已完成内核证明（全部零 `sorry`、零违规公理，日志见 `logs/build-interfacelaws.log` 与 `logs/AXIOMS.log`）。

| 规则 | `contracts`（`i < j ≤ xs.length`） | `seeded`（`i + 3 ≤ j` 且含成核三段） | `orderInvariant`（`OrderEmb` 保序不变） | `mirrorInvariant`（`OrderDual` 镜像不变） | `stable`（已确认前缀延拓稳定） | 汇总 `InterfaceLaws` 定理 | 范围与说明 |
|---|---|---|---|---|---|---|---|
| 九段规则 `carryNineRule p`（含默认档） | **已证** `carryNine_contracts` | **已证** `carryNine_seeded` | **已证** `carryNine_orderInvariant` | **已证** `carryNine_mirrorInvariant` | **已证** `carryNine_stable` | **已证** `carryNine_interfaceLaws` / `carryNine_default_interfaceLaws` | 对**任意** `p : CarryNineParams` 且宇宙多态 `u` 成立。`stable` 完整覆盖两种确认情形：得分 2 的首个升级块，以及 `coreBroken` 档无更早升级的 9 段封顶块（含 0 分与 2 分两支）。 |
| 无上限规则 `noCapRule` | **已证** `nocap_contracts` | **已证** `nocap_seeded` | **已证** `nocap_orderInvariant` | **已证** `nocap_mirrorInvariant` | **已证** `nocap_stable` | **已证** `nocap_interfaceLaws` | 锁定源码 `NoCap.lean:25` 的 `noCapRule : BlockRule.{0}` 宇宙固定为 0，故价格类型量化于 `Type`。`mirrorInvariant` 依赖已证引理 `departureIndex?_orElse_comm`（证明同一中枢的 `up`/`down` 离开互斥）与 `firstBreakOrExpand?_dual`。`stable` 依赖在线前缀扫描的前缀保持引理 `firstOnlineBreakOrExpand?_prefix`。 |
| 同级别规则 `sameLevelRule d sub` | **已证** `sameLevel_contracts`（条件 `LawContracts sub`；`d = 0` 无条件） | **已证** `sameLevel_seeded`（条件 `LawSeeded sub`；`d = 0` 无条件） | **已证** `sameLevel_orderInvariant`（条件 `LawOrderInvariant sub`；`d = 0` 无条件） | **已证** `sameLevel_mirrorInvariant`（条件 `LawMirrorInvariant sub`；`d = 0` 无条件） | **已证** `sameLevel_stable`（条件 `LawStable sub`；`d = 0` 无条件） | **已证** `sameLevel_interfaceLaws`、`sameLevel_zero_interfaceLaws`、`sameLevel_carry_interfaceLaws`、`sameLevel_nocap_interfaceLaws` | 对任意 `d : Nat` 成立；`d = 0` 时不调用 `sub`，对任意 `sub : BlockRule.{u}` 无条件成立；`d ≥ 1` 时已用九段（任意参数）与无上限两条子规则分别实例化完毕。 |

**证明闭环意义**：前序预研中 `CanonicalUniqueSpec` 的 `InterfaceLaws rule` 前件一直悬而未证；本轮 D 项 15/15 全部证出后，结合 `ExistenceSummary.lean` 中的 `closed_unique_from_fixed_*`，三条现行规则（含任意参数九段与任意深度同级别）均可直接无前件由规格得到唯一规范塔。

---

## 六、E、F 两项

### E 项：规则侧问题的登记（只登记，不裁）

**问题陈述**：同级别分解规则在目标层从当前起点 `i` 出发，遇到前导段不成核（`xs[i..i+3)` 无公共交）但后续三段成核（如 `xs[i+1..i+4)` 有公共交）时，该不该跳过或吸收前导段。

#### 1. 原文四步核对引文（`docs/chanlun/text/blog/038-第38课.md`）

本文已与固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 逐字节比对（见 `refs/038-第38课.md`）。该课正文界标记 `---------↑正文---------` 位于 **第 44 行**；第 14 行、第 42 行为行首编注，第 34 行为小标题，均排除出正文。以下承重引文均满足四步核对（①行号准确、②逐字无删改、③在正文界 `:44` 之前且非行首注、④无行内注，对 `:22` 的括号异文单独照实标注）：

- **`038-第38课.md:18`**（正文界 `:44` 之前，无行首注，无行内注）：
  > 显然，一个好的分解，其分解规则下，必须保证分解的唯一性，否则这种分解就绝对不可能是好的分解。其中，最简单的就是进行同级别分解。所谓同级别分解，就是把所有走势按一固定级别的走势类型进行分解。根据“缠中说禅走势分解定理”，同级别分解具有唯一性，不存在任何含糊乱分解的可能。
- **`038-第38课.md:22`**（正文界 `:44` 之前，无行首注；注：该行后半句含括号三字「延伸出（延伸成）6段」，下仅摘前两句无括号部分，并将含括号句单独列出）：
  > 对于这种同级别分解视角下的操作，永远只针对一个正在完成着的同级别中枢，一旦该中枢完成，就继续关注下一个同级别中枢。注意，在这种同级别的分解中，是不需要中枢延伸或扩展的概念的，对30分钟来说，只要5分钟级别的三段上下上或下上下类型有价格区间的重合就构成中枢。
  > （同句后文照实记，含括号异文三字：如果这5分钟次级别延伸出（延伸成）6段，那么就当成两个30分钟盘整类型的连接，在这种分解中，是允许盘整+盘整情况的。）
- **`038-第38课.md:24`**（正文界 `:44` 之前，无行首注，无行内注）：
  > 有人可能马上要问，同级别分解的次级别分解是否也是同级别分解的。答案是，不需要。这里在思维上可能很难转过弯，因为一般人都喜欢把一个原则在各级别中统一运用，但实际上，你完全可以采取这样的分解形式，就是只要某级别中进行同级别分解，而继续用中枢扩展、延伸等确定其次级别，这里只涉及一个组合规则的问题，而组合的规则，是为了方便操作以及判断，只要不违反连接的结合律以及分解的唯一性，就是允许的，而问题的关键在于是否明晰且易于操作。
- **`038-第38课.md:26`**（正文界 `:44` 之前，无行首注，无行内注）：
  > 说得深入一点，走势分解、组合的难点在于走势有级别，而高级别的走势是由低级别构成的，处理走势有两种最基本的方法，一种是纯粹按中枢来，一种是纯粹按走势类型来，但更有效的是在不同级别中组合运用。因此，完全合理、不违反任何理论原则的，可以制定出这样的同级别分解规则：在某级别中，不定义中枢延伸，允许该级别上的盘整+盘整连接；与此同时，规定该级别以下的所有级别，都允许中枢延伸，不允许盘整+盘整连接；至于该级别以上级别，根本不考虑，因为所有走势都按该级别给分解了。
- **`038-第38课.md:28`**（正文界 `:44` 之前，无行首注，无行内注）：
  > 按照以上的同级别分解规则，用结合律很容易证明，这种分解下，其分解也是唯一的。
- **二级旁证（答疑区，位于正文界 `:44` 之后，仅作参考，不作正文依据）**：
  - `038-第38课.md:300`：「3、级别分解中的起点问题，走势中任意一高低点都可做一个走势类型的分界点吗？=当然不是，必须是前面走势类型的结束点。」

**原文留白总结**：第 38 课正文只明确了目标层不延伸、允许盘整加盘整、三段重合即成枢及唯一性原则，未明确规定起点首三段不重合而后续三段重合时前导段应留白、吸收还是跳过。

#### 2. 候选读法与在 `1,0,3,2,3` 上的内核求值结果

测试输入 `bS = prices [1, 0, 3, 2, 3]` 包含 4 个严格交替共端段：段 0 为 `[0, 1]`（向下），段 1 为 `[0, 3]`（向上），段 2 为 `[2, 3]`（向下），段 3 为 `[2, 3]`（向上）。内核定理 `ruleSide_bS_candidates_eval`（`decide +kernel`）已验证：`Center.window? bS 0 3 = none`，`Center.window? bS 1 4 = some ...`，`firstSeedFrom bS 0 = some 1`。

| 候选读法 | 规则含义 | 在 `1,0,3,2,3`（`d = 0`）上的求值与塔结果 | 与现行 `LevelTower` 及 `InterfaceLaws` 的关系 | 备注 |
|---|---|---|---|---|
| **候选 E-A（现行 `sameLevelRule`：锚死起点 `i`，不跳过前导段）** | 仅当 `j = i + 3` 且 `[i, i+3)` 成核时给出块尾 | `ends(0) = []`，`ends(1) = [(4, 0)]`；旧规范无塔（`missing_S_any`），新规范唯一塔为空塔 `[]`（`z6_sameLevel`） | 满足 `InterfaceLaws` 与 `MinThree`；每块严格 3 段 | 把不成核前导视为「从起点 0 起尚无完成块」 |
| **候选 E-B（搜前导段并吸收进块，`sameLevelAbsorbLeadRule`）** | 从起点 `i` 找首个成核位置 `s = firstSeedFrom xs i`，将 `[i, s + 3)` 整块闭合 | `firstSeedFrom = some 1`，`ends(0) = [(4, 0)]`；切点 `[[0, 4]]` 同时满足 `ValidDecomp`、`IsLocalCanonical`、`IsTopZeroCanonical`（`ruleSide_bS_candidates_eval`） | 与 `carryNineRule`（`searchLead = true`）和 `noCapRule` 的前导吸收一致；但目标层单块长度可大于 3 段（此处为 4 段） | 内核定理 `ruleSide_absorbLead_depth1_missing_old` 证得：在 `d = 1` 委托默认九段、输入 `bC` 上仍无旧规范塔；故只恢复 `d = 0` 旧规范存在性，不能替代规范侧修改 |
| **候选 E-C（跳过前导段但不吸收，仅取成核三段 `[s, s+3)`）** | 跳过段 0，只把 `[1, 4)` 记为中枢块，前导段归连接段或丢弃 | `Center.window? bS 1 4 = some ...`，但块起点为 1 非 0 | 在现行 `LevelTower` 中无法表示为锚定 0 的连续切点行（`CutChain.anchoredZero`）；若将 `[0, 1)` 单列为块 `[0, 1, 4]` 则违背 `InterfaceLaws` 的 `seeded`（需至少 3 段含核）与 `MinThree` 停机前提 | 与旧教义 `zhongshu.md` Z-5（连接段不属于任何中枢）直觉更近，但需要改动塔切点模型或单独区分连接段类型 |

本票对规则侧问题**只登记，不裁定**，留待后续专门的规则语义票决定。

---

### F 项：旧教义里的既有裁定（必查）

以下三份文件均为固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的正本副本（见 `refs/`），在本包中作旁证登记：

| 文件与行号 | 既有裁定编号与原话摘要 | 涉及主题 | 与本票候选的关系 |
|---|---|---|---|
| `.chanlun/definitions/level_recursion.md:20-32,112-141` | #815 M-3：级别是自下而上递归构造的相对层级编号（`level_id : ℕ`），无绝对锚点，底只是编号原点 | 级别递归、塔扫描 | **一致**：与 `LevelTower` 的相对层深 `k : Nat` 与逐级粗化架构一致 |
| `.chanlun/definitions/level_recursion.md:67-72,335-345` | 递归终止条件为某层已结算走势数不足 3 段时自然终止；`settled=False` 的末段不参与上级构造，实时数据中最高级别总是不完整的 | 塔扫描、顶层未完成态 | **一致**（大方向一致，细则**未涉及**）：承认最高层可留未完成尾巴与空塔，与顶层只查起点 0 的「承认从起点 0 起尚无完成块」一致；但未讨论顶层起点 0 不成块而非零起点成块的特殊情况 |
| `.chanlun/definitions/level_recursion.md:278-292` | #827（指向 ADR 0011）：纵向往上造级别（递归、用延伸/扩展），横向同级别分解是选定一层一次性切分、不用延伸/扩展、单向消费纵向产出不回流 | 规范分解、同级别分解 | **一致**：与 `sameLevelRule d sub` 在 `k < d` 委派延伸规则、`k = d` 不延伸切分、`k > d` 停止升层的分层语义一致；未涉及顶层条款与前导段问题 |
| `.chanlun/definitions/fenjie.md:11,17-19,25-29` | #812 S-6、#827、#1151：「造唯一、读可多」，构造只有一套自底向上递归塔，同级别分解属读法侧，唯一性落在每一种读法内部；旧语义基为 `CanonicalQuotientTower.lean` 的 `canonical_representative_unique` | 规范分解、唯一分解 | **一致**：强调每种分解口径内部必须有实质唯一分解定理，支持 A 项为 `CanonicalUniqueSpec` 补齐实质下界、排除平凡空谓词 |
| `.chanlun/definitions/fenjie.md:18,42` | 读法口径 S 扫描：条件 seed、恒三格、禁延伸、允许盘整加盘整、唯一性不变式 | 同级别分解、前导段 | 恒三格与禁延伸**一致**；前导不成核段如何处理在 `fenjie.md` 正文**未涉及**（仅指针指向 ADR 0011 与 `operation.rs`） |
| `.chanlun/definitions/fenjie.md:28,41` 与 `.chanlun/definitions/zhongshu.md:398-414` | #812 Z-5（R8）：续扫锚从 B 口径（`i = j`）改为 C 口径（跳过突破段，`last + 2`），突破段（连接段）不属于任何中枢，明确排除相邻中枢共用段 | 续扫锚、前导段、塔扫描 | **相反**（存在建模差异）：Z-5 要求突破段/连接段独立于中枢之外且不得被吞入中枢；而 `formal_math` 的 `LevelTower` 是连续无间隙块切分，`carryNineRule`（`searchLead = true`）、`noCapRule` 与 E 项候选 E-B 均通过 `firstSeedFrom` 把前导段吸收进下一个块中 |
| `.chanlun/definitions/zhongshu.md:24,29-37` | #812 S-6：造唯一、读可多；塔与第 38 课同级别分解是两条合法分解方式，唯一性落在每一种读法内部 | 规范分解、唯一分解 | **一致**：与 `formal_math` 把默认九段、无上限、同级别分别建模为 `BlockRule` 实例并在各自规则下证明规范塔存在唯一一致 |
| `.chanlun/definitions/zhongshu.md:65-70,81-93` | #812 Z-1、Z-3：总缝与收敛判别式在可达输入域上评估；构成中枢的三段方向须交替（L0 恒真，上级无保证） | 塔扫描、可达输入域 | **部分相反但本票反例完全合规**：`formal_math` 中枢窗口不要求方向交替，且接口律与存在性定理量化于一般段列（比旧教义要求更强）；本票旧规范无塔反例（`bC`、`bN`、`bS`、`bC22`、`bN28`、`bS1C`、`bS1N`）全部经内核证为严格交替共端 `Zigzag`，均落在可达输入域内 |
| `.chanlun/definitions/zhongshu.md:71-79` | #812 Z-2：中枢核心要求严格 `ZD < ZG`，单点核心不算中枢 | 中枢定义 | **相反**（独立正交差异）：`formal_math` 的 `Center.window?` 允许 `ZD ≤ ZG`；该差异与本票顶层条款和唯一性规格下界正交，但影响具体中枢实例边界 |
| `.chanlun/definitions/zhongshu.md:95-114` | #812 Z-8：上级中枢由三个次级别走势单元构成，两中枢间的连接段本身是一个次级别走势单元 | 塔扫描、前导/连接段 | **未涉及**（与本票块切分粗化模型不同，属独立架构问题） |
| `.chanlun/definitions/zhongshu.md:250-252` | #1478 裁定二（§4.1 端点条款）：延伸测试取全单元口径，离开后停在核心外的回抽段归连接段，下一中枢自其后一单元起扫 | 塔扫描、续扫锚 | 延伸测试全单元口径与 `extRun` **一致**；连接段归属同 Z-5 与 `LevelTower` 连续切分存在差异 |
| `.chanlun/definitions/zhongshu.md:268-318` | #812 S-4、附①、附②、Z-4：升级阈值固定 9 段不可配置且优先于延伸；无波动段不计入升级；满 9 段按每 3 段重切并重算子中枢核心再由上级涌现 | 九段规则、塔扫描 | 9 段阈值优先于继续延伸**一致**；参数可配置化、无波动段未过滤、以及整块 9 段闭合 vs 本级重切为子中枢存在**相反 / 建模差异** |
| `.chanlun/definitions/zhongshu.md:322-351` | #812 S-3：中枢破坏等价于第三类买卖点（离开加回抽不回），单段脱核结算属残缺实现 | 块闭合规则 | 与 `carryNineRule` 默认 `coreBroken` 档（九段前单段脱核截块）**相反**；与 `noCapRule`（需离开加回试第三类事件或扩展后枢）较接近 |
| 三份正本全局核查 | 顶层全起点与顶层起点 0 之争；同级别规则前导不成核段如何归属 | 规范塔顶层条款、前导段 | **未涉及**：旧 Rust 塔扫描逐段向右查找首个成核窗，未出现 `IsLocalCanonical` 顶层全起点条款导致的无塔现象，三份旧正本亦未对同级别前导不成核段作专门裁定 |

---

## 七、没做完或证不出的

按如实回报原则，本轮未做项、范围限定与未证边界如下：

1. **未修改主干受锁文件，未运行七步门禁**：按票面与任务要求，本票只出研究结论、定理与见证；主工作副本 `src/Chan/Defs` 与固定提交逐字节一致，草稿替换仅在独立副本完成且未跑七步门禁。改声明体需另开 `decl` 票。
2. **`noCapRule` 的宇宙层级限定**：由于锁定源码 `Chan/Defs/Level/NoCap.lean:25` 定义的 `noCapRule` 类型为 `BlockRule.{0}`（非宇宙多态），因此关于 `noCapRule`（及以其为子规则的 `sameLevelRule d noCapRule`）的全部定理（`nocap_det`、`nocap_minThree`、`nocap_interfaceLaws`、`z4_nocap*`、`nocap_satisfies_all_five`、`closed_unique_from_fixed_nocap`）均在 `Type 0` 上证明，无法在不修改锁定定义的前提下提升为宇宙多态 `Type u`。
3. **非默认 `CarryNineParams` 在旧规范下的反例覆盖**：对**新规范**（顶层只查起点 0）和 **五项 `InterfaceLaws`**，已覆盖全部 8 种 `CarryNineParams`（全称量化 `p : CarryNineParams`）。对**旧规范**（顶层全起点），已证明 `p.timing = .seeded ∧ p.searchLead = true` 时（2 种组合）全称存在唯一（无反例），并给出了默认档 `⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩` 的反例 `bC` 与 `⟨.seeded, .afterNine, .mayIncludeFirst, false⟩` 的反例 `bS`；其余 4 种非默认组合（`coreBroken + requireEntry` 或 `coreBroken + searchLead = false` 等）未逐一构造独立的旧规范无塔见证。
4. **旧规范无塔而新规范非空恢复塔的最小长度下界**：已复编内核证出默认九段 22 段（`bC22`）、无上限 28 段（`bN28`）、深度 1 同级别 13 段（`bS1C`）与 17 段（`bS1N`）的非空恢复见证，但未对更短长度（例如默认九段 11 至 21 段、无上限 11 至 27 段）做全量穷举或最小长度下界证明。
5. **规则侧 E 项未做裁定**：按要求只登记原文四步引文、候选读法与 `1,0,3,2,3` 上的内核求值结果，未替原文在 E-A / E-B / E-C 之间裁定，亦未为候选 E-B 证明完整的五项 `InterfaceLaws` 或新旧规范全称存在性。
6. **高维非交替输入上的 `sameLevel` 以外一般规则探索**：对于 A 项推荐的写法四B，仅在三条现行规则上完成了实例化验证；若后续新增自定义 `BlockRule`，须自行证明 `InterfaceLaws`、`DeterministicRule` 与 `MinThree` 才能实例化。

---

## 八、产物清单与 sha256、`Chan/Defs` 摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 1. `Chan/Defs` 摘要对比结果

- 对比对象：主工作副本 `src/Chan/Defs`（27 个文件）对比 `defs-before.sha256`、`defs-new4.sha256`、参考目录 `/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/work_NEW4/Chan/Defs` 以及 GitHub 固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 `formal_math/Chan/Defs/`。
- 结果：**27/27 个文件逐字节完全一致**，`logs/defs-diff.log` 为 0 字节，`logs/defs-commit-check.log` 显示 `matched=27/27 mismatched=0`。
- 清单文件：
  - `defs-before.sha256`（开工前原件摘要）
  - `defs-new4.sha256`（`NEW4` 对照摘要）
  - `defs-after.sha256`（收工后主工作副本摘要，与前两份逐行一致）
  - `logs/defs-diff.log`（空 diff 日志）
  - `logs/defs-commit-check.log`（与固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 git blob 核对日志）

### 2. 公理日志与构建日志位置

全部位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-2475-tower/logs/`：

| 日志文件 | 内容说明 |
|---|---|
| `logs/AXIOMS.log` | 6 个 `Research/ChanExplore` 模块全部显式定理的统一 `#print axioms` 汇总（均仅含标准公理 `propext`、`Classical.choice`、`Quot.sound`，0 违规公理） |
| `logs/hygiene-check.log` | 6 个 `Research/ChanExplore` 文件的卫生扫描结果（`sorry`、`admit`、`native_decide`、`axiom` 声明、`unsafe`、`partial`、`implemented_by`、`extern`、`opaque`、`ofReduceBool`、`trustCompiler` 全部 0 命中） |
| `logs/build-greedy.log` | `Research/ChanExplore/Greedy.lean` 从零重编与公理输出 |
| `logs/build-rules.log` | `Research/ChanExplore/Rules.lean` 从零重编与公理输出 |
| `logs/build-topzero.log` | `Research/ChanExplore/TopZero.lean` 从零重编与公理输出 |
| `logs/build-interfacelaws.log` | `Research/ChanExplore/InterfaceLaws.lean` 从零重编与公理输出（D 项 15/15 证明） |
| `logs/build-lowerbound.log` | `Research/ChanExplore/LowerBound.lean` 从零重编与公理输出（A 项核心证明） |
| `logs/build-existence.log` | `Research/ChanExplore/ExistenceSummary.lean` 从零重编与公理输出（B 项全参数与补齐证明、E 项内核求值与闭环定理） |
| `logs/swap-chan-build.log` | C 项独立草稿树全量 39/39 `Chan` 模块串行编译日志（0 报错 0 警告） |
| `logs/swap-lock-diff.log` | C 项全仓 3,424 条 `FM-lock-v3` 语句锁对拍日志（仅 `Chan.Defs.Level.IsLocalCanonical` 1 条变化）与全 39 模块引用闭包 |
| `logs/swap-with-spec-lock-diff.log` | 附加实测：同时采纳 A4 推荐写法四B 时的全仓 3,424 条 `FM-lock-v3` 语句锁对拍日志（恰好 2 条变化） |
| `logs/defs-diff.log` | 主工作副本 `src/Chan/Defs` 摘要与源码对比空 diff |
| `logs/defs-commit-check.log` | 主工作副本 `src/Chan/Defs` 与提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 27/27 blob 核对记录 |

### 3. 核心产物清单与 SHA-256

完整清单保存在同目录 `SHA256SUMS` 文件中，核心研究源码、脚本与日志的 SHA-256 摘要如下（不含 `REPORT.md` 自身与 `SHA256SUMS` 自身以免自指，二者的摘要见最终提交记录）：

```text
dc51de6d7a1b4b5cadb6e3c5c81f96f48a4825442fcc8cd2a8cf4992c3c5595e  lean-run.sh
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  defs-before.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  defs-new4.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  defs-after.sha256
f44d2a3ffed74f431f42fdaf8c7a9ea9bb1192915fdcafd34955add04cd75853  Research/ChanExplore/ExistenceSummary.lean
1c1f979bb1413927a2863da1b23afb34ce860b44ed18c2c02668138dfc96836d  Research/ChanExplore/Greedy.lean
56d8671871f3c21b4087a56586c24d9e8c3e0125b0baa40c724d8bb417a4517e  Research/ChanExplore/InterfaceLaws.lean
882fc63ea4c3fd6870296bc4bf9b4f0742f4b83aeae4b1840a059dabc60637e9  Research/ChanExplore/LowerBound.lean
921ed892293df311dcf8ede3261e5ab777b4e3f09f40917c2cad952d73363fdd  Research/ChanExplore/Rules.lean
9e76fad66aab0f12d35abb4310d177c9cc0c84a6f2e8d88b4ac719d7e93cdd64  Research/ChanExplore/TopZero.lean
5fb3e7aa3602b451d1a745e65c59af87f1783cdecc1123965bb26198ff5f1473  swap-experiment/AuditSwap.lean
8f48df196707c5e715a3eebf50bd2c40c51ce6bfd55cbf18c4b91d3c7fb13aa8  swap-experiment/SWAP.diff.txt
1ca49e339ecfd81062da7c968881fb276c3a53202e9284f2b3d177385881c08a  swap-experiment/build_chan_all.py
983ce94575d61ed645fcc753eb59f9a28e8e749826a30d7bf87f19721baedc7b  refs/038-第38课.md
a9bed61513cca02a6422c97f0b0a2393de1c855da203af5f280c4730727255a1  refs/fenjie.md
6eb232469fa30e0cccd29d1d62aa04fe40c9297f356eaf36e7ac7b10708dc36e  refs/level_recursion.md
47165dd3c3c9d5a7a820c8dca836d4252a2b384702352d843c683d1abcb6588f  refs/zhongshu.md
716c7a7c98c15e72f3cd6993f3fb770f885a254c6ed61194bc7870cb56d73284  logs/AXIOMS.log
5f1b9eae096dc8a2f5c79bdbfbeff421d9e969537893579dd9e04d6492a26dc5  logs/build-existence.log
37a86208deaa0361d5926b74a9e335e781b1c2ec23bb500adc683e60d25e8a7d  logs/build-greedy.log
c098ebfa02adbdc53f60ba57140895f49a4bbc1722677f32ea38f47559b8c55c  logs/build-interfacelaws.log
10051437771438d88aac111ad6585023b9fcb7b78f7d9dfed845b688c940ccb9  logs/build-lowerbound.log
33906466b6bc87fbc7786f7e027120ff4d8b4d9c357ad1f4b0685f098575bc10  logs/build-rules.log
ff70ba533684b39370d7825cdfad7c495837172b2d9eeff7cd4cb75e8b1c165d  logs/build-topzero.log
a4e14057148e92512130999253c3a1d93d905042b0a5857802510e44896e0e9a  logs/defs-commit-check.log
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  logs/defs-diff.log
996f61293456bd92b33655ff20f8fe753af1d7e1545461044fe259452b0d5f20  logs/hygiene-check.log
c5de58241b80ce54816c951c5833db1dcb001b946078f7e91e07853f98cb2fa4  logs/swap-chan-build.log
e61e332ddde7ce39c12dbd69db8c172bf86661814d69d67b8ac65b5055fb7eaf  logs/swap-lock-diff.log
a45a64bc5fcf815fb8dd32e1076440a4876a25ae980449bb0d9f3b567b62a320  logs/swap-with-spec-lock-diff.log
```

### 4. 镜像同步与提交 SHA

- 同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2475-tower"`
- 镜像目标分支：`wip/fm-pre-research-mirror`
- 镜像目录路径：`pre-research/fm-pre-2475-tower/`
- 镜像提交 SHA：由于向报告正文回写提交 SHA 会改变文件内容并导致新的提交哈希（自指循环），最终推送给出的提交 SHA 在任务收尾最终回复中精确回报，并与上述分支最新提交严格对应。
