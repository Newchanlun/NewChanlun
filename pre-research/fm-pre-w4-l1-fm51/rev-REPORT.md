# FM-51（#2730）修订与追加陈述的非作者复核与合稿报告

- 票号：#2730（仓库 `Newchanlun/NewChanlun`，FM-51，M19a 命名假设与条件定理）
- 任务书：`pack/w4-stmts` 提交 `29bbf9238fcc8bb66f3d9784f1b871f493f41ad2` 路径 `pack/w4-stmts/briefs/REV-FM-51.md`（SHA-256 `3146c3dc9108b48f08af9b5c741d70c0bd19c611261f792027d2fd76b43cf7ae`，核对一致）
- 复核对象（`pack/w4-stmts` 提交 `60ef700e31ab17f3a4d35cbab7a09c63ddd01024`）：
  - `pack/w4-stmts/draft/Fm51Stmts.revised.lean`（SHA-256 `da0a27978c00d91d239e0e4b61e9f5137064fad6ec3e077c0dead423a6806e9f`，核对一致）
  - `pack/w4-stmts/draft/Fm51Witnesses.revised.lean`（SHA-256 `9b6e47193fff434b48e40003c8f4b92d00017e86aec4bcd85ad62ae4d65c12fc`，核对一致）
  - `pack/w4-stmts/cex-local/fm51/REPORT.md` 与 `pack/w4-stmts/cex-local/fm51/inertia_macd_bounds.py`（作为待核对象全文阅读）
- 对照原稿：`pack/w4-stmts` 提交 `94d49aba16e4d220ff30449b92ba3f2487204465` 的 `Fm51Stmts.lean`（SHA-256 `37d4c5818d03df0207314381a80d858802bed870632326571c26abaed0948e16`）与 `Fm51Witnesses.lean`（SHA-256 `b582c9ae8777bcbc0ef5517ed65e4164b4a39d72e37db1f5a7cbfdd11d7548d9`）；起草报告 `wip/fm-pre-research-mirror` 提交 `cb09b3cd739b37ca45857d89a4f0cc393d7fe306` 的 `pre-research/fm-pre-w4-draft-fm51/REPORT.md`。
- 主干基线：`2663371682bef0190d9b2f47372d38bd724701f3`（核心定义读自基线检出内的 `formal_math/Chan/Hypotheses/Dynamics.lean`、`formal_math/Chan/Proxy/Macd.lean`、`formal_math/Chan/Proxy/Ema.lean`、`formal_math/ChanTest/Closeout2322Witnesses.lean`）。
- 性质声明：合稿陈述文件 `Fm51Stmts.lean` 的 27 条定理均为待证目标（`sorry`），不是已证事实；合稿见证文件 `Fm51Witnesses.lean` 的 22 条见证均在基线上由 Lean 4.36.0 内核以 `-DwarningAsError=true` 编译通过，零 `sorryAx`。

## 0. 环境与磁盘读数

### 0.1 macOS 宿主机 `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    55Gi    22%    459k  579M    0%   /
/dev/disk3s5         926Gi   826Gi    55Gi    94%     16M  579M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   917Gi    15Gi    99%     14M  152M    8%   /Volumes/AgentStorage
OrbStack:/OrbStack   110Gi    58Gi    52Gi    53%       0     0     -   /Users/silencehan/OrbStack
```

### 0.2 OrbStack Linux（`ubuntu`）`df -h` 与隔离环境

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       111G   59G   53G  53% /
mac             932G  917G   15G  99% /mnt/mac
```

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 零写操作、零 `git fetch`、零建工作树。
- 隔离工作目录位于 OrbStack Linux `/var/tmp/fm-pre-w4-rev-fm51/repo`：使用无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout` + `git sparse-checkout set formal_math scripts`），检出基线提交 `2663371682bef0190d9b2f47372d38bd724701f3`。
- 依赖挂载：将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 通过 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂至 `formal_math/.lake/packages`（`findmnt` 确认为 `ro`）。工具链按 `scripts/fm_env.sh` 定位为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu)`，仅离线构建 6 个必需目标模块（`Chan.Hypotheses.Dynamics`、`Chan.Proxy.Macd`、`Chan.Proofs.DynamicsCrossing`、`Chan.Proofs.DivergenceLimitsBoundedTerm`、`ChanTest.DynamicsCrossingWitnesses`、`ChanTest.Fm2556NestedAndLimitsWitnesses`），未写金源、未编 Mathlib。
- 收尾已先卸载 `formal_math/.lake/packages`，经 `findmnt -R /var/tmp/fm-pre-w4-rev-fm51` 确认无残留挂载点后删除 `/var/tmp/fm-pre-w4-rev-fm51`，未触碰 `/var/tmp/` 下任何其他目录或挂载点。

## 1. 第一件：非作者核验

### 1.1 结论摘要

修订与追加：可冻结 6 条，须改 0 条，须删 0 条；原稿 3 条删除全部确认适当；2 条新增见证内核通过（但 `caseFPath` 存在一处文档与报告事实失真及第三条界空区间细节，记入第 1.3 节与第 3 节观察，不构成陈述阻断）。本轮阻断数：0。

### 1.2 逐条核验表

#### A. 替换与追加的 6 条陈述（`Fm51Stmts.revised.lean`）

| # | 声明名 | 来源动作 | 票面对应 | 判定 | 核验摘要（实算 / 穷举 / 读陈述 / 探针） |
|---:|---|---|---|---|---|
| 1 | `exists_efficient_identical_market_for_path` | 替换原第 2 条 | 第 2 项 | 可冻结 | 单参与者 `⟨0⟩`、每时刻单笔 `x t` 构造满足全部三项；小模型 27 条路径全通过；修复了原稿存在量词选 `value` 的空洞性；6 战术探针 0/6 闭合 |
| 2 | `efficientPriceMarket_exists_value` | 追加 | 第 2 项 | 可冻结 | 令 `value pre := tradePrice m (pre.length - 1)`，由 `prefixOf m.tape (t+1)` 长度单射直接成立；1458 个小市场（H=3）0 失败；6 战术探针 0/6 闭合 |
| 3 | `core_hit_in_closed_window` | 追加 | 第 6 项 | 可冻结 | 组合 `crossing_in_closed_window` 与 `core_hit_in_window_of_step_le_width`；47162 个合法实例（双向）0 违例；联合前提可满足且四个前提逐一必要；步长前提准确消解与 D2 否定的表面冲突；6 战术探针 0/6 闭合 |
| 4 | `macd_dif_dea_le_at_top_of_inertia` | 追加 | 第 3 项 | 可冻结 | 核表示 500 条随机有理路径 0 误差；级数闭式精确为 133 与 161；整数二阶差分 295245 条路径（1177628 见顶下标）、分数二阶差分 46875 条路径（126919 见顶下标）与 2000 条长视界路径（44750 见顶下标）全为 0 违例；6 战术探针 0/6 闭合 |
| 5 | `price_rises_of_dea_gt_of_inertia` | 追加 | 第 3 项 | 可冻结 | 第 4 条 DEA 分量的精确逆否；长视界 170589 个 `DEA > 161` 样本全部满足 `price t < price (t + 1)`；前提可满足；6 战术探针 0/6 闭合 |
| 6 | `green_bar_before_top_of_dea_gt_of_inertia` | 追加 | 第 3 项 | 可冻结 | 由第 4 条得 `DEA_t ≤ 161a < DEA_s` 推出 `s < t` 及某 `u ∈ (s, t]` 有 `DEA_u < DEA_{u-1}`，再由精确恒等式 `hist_u = 8 * (DEA_u - DEA_{u-1})` 得 `hist_u < 0`；长视界 310390 对 `(s, t)` 0 违例；`u ≤ t` 严格必要；6 战术探针 0/6 闭合 |

#### B. 核验的 3 条删除（相对起草稿 `Fm51Stmts.draft.lean`）

| # | 被删陈述名 | 核验判定 | 理由 |
|---:|---|---|---|
| 1 | `path_prop_iff_of_efficient_nonIdentical` | 删除适当 | 因 `efficientPriceMarket_exists_value` 对所有 `m` 成立，前提中的 `∀ value, EfficientPriceMarket m value → ...` 恒被吸收，逻辑上等同 `nonIdenticalTrading_constrains_no_path`，且文档串易误导读者以为价格有效性参与约束 |
| 2 | `path_prop_iff_of_fixed_lastTradeValue_nonIdentical` | 删除适当 | 与 `exists_efficient_nonIdentical_market_for_path` 一步互推（正向直接应用存在市场；反向取 `P y := ∃ m, tradePrice m = y ∧ EfficientPriceMarket m lastTradeValue ∧ NonIdenticalTrading m` 即得），纯属重复 |
| 3 | `nonIdenticalTrading_constrains_no_path` | 删除适当 | 由 `exists_efficient_nonIdentical_market_for_path` 舍去 `EfficientPriceMarket` 合取项一步推出，纯属重复 |

#### C. 核验的 2 条新增见证（`Fm51Witnesses.revised.lean`）

| # | 见证名 | 内核与公理 | 核验结论 |
|---:|---|---|---|
| 1 | `wit_inertia_constants_closed_form` | `-DwarningAsError=true` 通过，仅依赖 `[propext, Classical.choice, Quot.sound]` | 精确核验 `133`、`7`、`161` 三个有理数闭式，无误 |
| 2 | `wit_inertia_bounds_fail_without_inertia` | `-DwarningAsError=true` 通过，仅依赖 `[propext, Classical.choice, Quot.sound]` | Lean 定理类型本身为真且正确证出见顶前两步满足惯性、`¬ InertiaHyp caseFPath 1`、`t = 3` 处 `dif > 133`、`dea > 161` 及 `u ≤ 3` 无绿柱；但 `caseFPath` 在 `i = 7` 处走平一步产生第二处惯性违例 `d2(7) = +8`，因此报告与文档串「只有见顶那一步违反惯性」的说法失实（详析见 1.3.5 与第 3 节观察） |

### 1.3 第 1 点详析：三条惯性界与去惯性反例

所有精确有理数实算见脚本 `scripts/verify_fm51_independent.py`（日志 `logs/verify_fm51_independent.log`）与 `scripts/check_dif_variant.py`（日志 `logs/check_dif_variant.log`）。

1. **核表示与精确恒等式**：逐行对照基线 `formal_math/Chan/Proxy/Macd.lean` 与 `Ema.lean`，`stdMacd := MacdParams.firstValue 12 26 9` 的平滑参数为 `α_12 = 2/13`（`q_12 = 11/13`）、`α_26 = 2/27`（`q_26 = 25/27`）、`α_9 = 2/10 = 1/5`（`q_9 = 4/5`），首值播种下 `DIF_0 = DEA_0 = hist_0 = 0`。由归纳法可得：
   - `DIF_t = Σ_{j=0}^{t-1} k_j · (P_{t-j} - P_{t-j-1})`，其中 `k_j = (25/27)^{j+1} - (11/13)^{j+1} > 0`；
   - `DEA_t = Σ_{i=0}^{t-1} (1/5) · (4/5)^i · DIF_{t-i}`；
   - 对所有 `u ≥ 1`，`hist_u = 2 * (DIF_u - DEA_u) = 8 * (DEA_u - DEA_{u-1})`。
   以上三式在 500 条随机有理路径（`T ≤ 30`，含负数与分数价格）上与 `macdSeq` 逐点精确相等，误差 0 例。
2. **常数 133 与 161 的级数闭式与部分和**：
   - `Σ_{j≥0} k_j = (25/27)/(2/27) - (11/13)/(2/13) = 25/2 - 11/2 = 7`；
   - `Σ_{j≥0} (j+1) k_j = (25/27)/(2/27)^2 - (11/13)/(2/13)^2 = 675/4 - 143/4 = 532/4 = 133`；
   - `DEA` 级数和 `= 133 + ((4/5)/(1/5)) · 7 = 133 + 4 · 7 = 161`。
   - 逐 `t` 部分和 `S_dif(t)` 在 `t = 0..500` 上严格递增且严格小于 `133`（`S_dif(100) ≈ 132.355076`，`S_dif(500) ≈ 133 - 1.5e-13`）；`S_dea(t)` 在 `t = 0..200` 上严格递增且严格小于 `161`（`S_dea(100) ≈ 160.051654`，`S_dea(200) ≈ 160.999189`）。
   - 极值减速路径（二阶差分恒为 `-a`，`ΔP_{t+1} = 0`）在 `a ∈ {0, 1/3, 1, 5/2}`、`t = 0..34` 上精确达到 `a · S_dif(t)` 与 `a · S_dea(t)`。当 `a > 0` 时 133a 与 161a 对任意有限 `t` 严格不可达；当 `a = 0` 时常值路径取等 `0 = 133 · 0 = 161 · 0`，因此结论写 `≤` 是最紧且必要的写法。
3. **「见顶那根」读作 `price (t + 1) ≤ price t` 的合理性**：合理且唯一匹配票面。
   - 若改读作首根不涨 `price t ≤ price (t - 1)`（即 `ΔP_t ≤ 0`），则速度链变为 `ΔP_{t-j} ≤ j · a`，DIF 上确界变为 `133 - 7 = 126`，DEA 上确界变为 `126 + 28 = 154`，不再是 133 与 161。
   - 第二条界「DEA 高于 `161 * a` 时下一根必续涨」是 `price (t + 1) ≤ price t` 读法的直接逆否；若改读作 `price t ≤ price (t - 1)`，逆否命题只能说上一根上涨，与「下一根必续涨」不符。
4. **穷举验证与第三条界写法核对**：
   - 整数二阶差分穷举：`a = 1`、`v1 ∈ {-4, 0, 2, 7, 15}`、`d2 ∈ {-1, 0, 1}^10`（路径长度 12），共 `295,245` 条路径、`1,177,628` 个见顶下标，三条界违例 0 例。
   - 分数二阶差分穷举：`a = 1`、`v1 ∈ {-1/2, 1/2, 5/2}`、`d2 ∈ {-1, -1/2, 0, 1/2, 1}^6`，共 `46,875` 条路径、`126,919` 个见顶下标，违例 0 例。
   - 长视界随机检验：`a = 1`、`T = 160`、2000 条路径，共 `44,750` 个见顶下标、`170,589` 个 `DEA > 161` 样本（全部满足下根续涨）、`310,390` 对满足 `s ≤ t ∧ DEA_s > 161 ∧ P_{t+1} ≤ P_t` 的 `(s, t)`（全部在 `(s, t]` 内出现 `hist < 0`），违例 0 例。
   - 第三条界中「峰值」按 DEA 读、`s ≤ t` 与 `s < u ∧ u ≤ t` 的写法恰好：在前提下由 `DEA_t ≤ 161a < DEA_s` 自动推出 `s < t`，写 `s ≤ t` 既不丢真值又放宽前提；而 `u ≤ t` 不可收紧为 `u < t`，因为在 `t = 160` 的极值减速路径上取 `s = 159` 时 `DEA_159 ≈ 167.9845 > 161`、`P_161 = P_160`，区间 `(159, 160]` 仅含 `u = 160 = t` 一点（此处 `hist_160 ≈ -55.9908 < 0`）。
   - 补充检验 DIF 峰值变体（`DIF_s > 133a`）：在 `t ∈ {40, 80, 120, 160}`、`t - s ∈ {1, 2, 3, 5, 10, 20}` 上用线性规划（HiGHS）求「在 `(s, t]` 无绿柱且满足惯性与见顶条件下 `DIF_s` 的最大值」，最大仅得 `68.8385 * a`（远低于 `133 * a`），未发现反例。但该变体无法靠初等单调链直接证出，本稿将第三条界按 DEA 读并冻结是恰当选择。
5. **去惯性反例 `wit_inertia_bounds_fail_without_inertia` 逐项审计**：
   对 `caseFPath`（`[0, 2000, 4001, 6003, 5995, 5987, 5979, 5971, 5963]` 后恒取 `5963`）精确计算 `i = 0..10` 的二阶差分与 MACD：
   - `d2(0) = 1`，`d2(1) = 1`，`d2(2) = -2010`（违例 1，见顶那一步），`d2(3) = d2(4) = d2(5) = d2(6) = 0`，**`d2(7) = (5963 - 5963) - (5963 - 5971) = +8`（违例 2，尾部由每根跌 8 一步走平所致）**，`i ≥ 8` 后 `d2(i) = 0`。
   - 结论：**`caseFPath` 并非只在见顶那一步违反惯性**，在 `i = 7` 还有第二处违例 `|d2(7)| = 8 > 1`。反例先行脚本 `inertia_macd_bounds.py` 仅打印到 `i = 5` 且仅断言 `i < 2`，漏查了尾部走平步。由于 Lean 定理 `wit_inertia_bounds_fail_without_inertia` 的正式类型只断言 `∀ i < 2, |d2(i)| ≤ 1` 与 `¬ InertiaHyp caseFPath 1`，定理本身为真且过内核；但反例先行报告与见证文档串中「只有见顶那一步违反」的表述不准确，须在文字预审或后续修订中更正（若把尾部改为恒速续跌或每步减速 1 至 0，则全自然数域上确仅 `i = 2` 违反）。
   - 三条界是否同时失效：在 `t = 3` 处 `caseFPath 4 = 5995 ≤ 6003 = caseFPath 3`，精确有理数 `DIF_3 = 35398404272/43243551 ≈ 818.5823 > 133`、`DEA_3 = 275584591072/1081088775 ≈ 254.9139 > 161`，第一条与第二条界直接失效。对于第三条界，按文档串取 `s = t = 3` 时，`3 ≤ 3` 与其余前提成立而 `(3, 3]` 为空，结论形式上失效；由于 `DEA_2 = 70222628/616005 ≈ 113.9968 < 161`，以 `t = 3` 为见顶下标不存在严格 `s < 3` 满足 `DEA_s > 161`。不过若取 `s = 3, t = 4`（`caseFPath 5 = 5987 ≤ 5995 = caseFPath 4`），则 `DEA_3 ≈ 254.91 > 161` 且 `hist_4 ≈ 1357.55 > 0`，第三条界在非空区间 `(3, 4]` 上同样失效（只是现行见证仅断言到 `u ≤ 3`）。

### 1.4 第 2 点详析：第 2 项的改与删

对照基线 `formal_math/Chan/Hypotheses/Dynamics.lean:113-154` 中的 `TaggedMarket`、`tradePrice`、`EfficientPriceMarket`、`NonIdenticalTrading` 与 `Fm51Stmts.revised.lean:59-60` 的 `lastTradeValue`：

- `EfficientPriceMarket m value` 定义为 `∀ t, tradePrice m t = value (prefixOf m.tape (t + 1))`。由于 `(prefixOf m.tape (t + 1)).length = t + 1` 对 `t` 单射，任何市场 `m` 都可由 `value pre := tradePrice m (pre.length - 1)` 满足 `EfficientPriceMarket m value`。这直接证实 `efficientPriceMarket_exists_value` 为真，同时证实原第 2 条 `exists_inefficient_identical_market_for_path` 中的 `∃ value, ¬ EfficientPriceMarket m value` 与原第 3 条 `path_prop_iff_of_efficient_nonIdentical` 中的 `∀ value, EfficientPriceMarket m value → ...` 均因估值自由而空洞。
- 替换后的 `exists_efficient_identical_market_for_path` 固定估值 `lastTradeValue`，并断言单人自我交易市场（`¬ NonIdenticalTrading m`）在满足 `EfficientPriceMarket m lastTradeValue` 的同时也能投影出任意轨迹 `x`，与 `exists_efficient_nonIdentical_market_for_path` 形成非平凡对偶，贴合票面第 2 项与 [072:32]。
- 若试图在 `exists_inefficient_identical_market_for_path` 中简单把估值固定为 `lastTradeValue`（即要求 `¬ EfficientPriceMarket m lastTradeValue`），则对恒零轨迹 `x = 0` 不成立（小模型 `H = 3` 穷举全部 1458 个市场，恒零轨迹上 `¬ EfficientPriceMarket m lastTradeValue` 的市场数为 0）。
- 三条删除（`path_prop_iff_of_efficient_nonIdentical`、`path_prop_iff_of_fixed_lastTradeValue_nonIdentical`、`nonIdenticalTrading_constrains_no_path`）全部理由成立，无须恢复其中任何一条。

### 1.5 第 3 点详析：`core_hit_in_closed_window`

- 联合前提可满足性：构造实例 `anchor = [3, 5]`（核宽 2）、`onset = 0`、`side = .up`、`price = [6, 6, 5, 4, 4, ...]`、`restore(p) = 1 (p < 3) / -1 (p > 5) / 0 (核内)`、`strength = 1`、`budget = 1`，则残余推力序列为 `[0, 0, 1, 0, 0, ...]`（正部和 `= 1 ≤ budget`），`closedWindow = 2`，窗口 `(0, 3]` 内每步变化 `|ΔP| ≤ 1 ≤ 2`，且在 `t = 2, 3` 落入闭核 `[3, 5]`。
- 有界穷举：双向（`.up` 与 `.down`）、核 `[0, hi]`（`hi ∈ {0, 1, 2}`）、`strength ∈ {1, 2}`、6 步视界下，共检出 `47,162` 个满足全部前提与窗口约束的实例，落核违例 0 例。
- 四个前提逐一必要：
  - 去 `he`：恒定价格 `6`、核 `[3, 5]`、核外回复 `-1`，满足 `hp`、`hout`、`hstep`，永不落核。
  - 去 `hp`：匀速外移 `6 + t`、零回复场、预算 `0`，满足 `he`、`hout`、`hstep`（步长 `1 ≤ 2`），永不落核。
  - 去 `hout`：恒定价格 `2`、`side = .up`、核 `[3, 5]`、核下回复 `+1`，残余推力恒为 `-1` 故 `he`（预算 `0`）、`hp`（强度 `1`）、`hstep`（步长 `0 ≤ 2`）全成立，且 `closedWindow = 0`、窗口 `(0, 1]` 仅含 `t = 1` 处价格 `2 ∉ [3, 5]`。
  - 去 `hstep`：主干 `consolActiveAgreement`（`wit_hypotheses_cross_without_core_hit`，核 `[3, 5]` 核宽 `2`，步长 `6`）与 D2 过冲模型（`overshootModel`，核 `[1, 2]` 核宽 `1`，步长 `3`）均越沿而永不落核。
- 与主干 D2 否定结果的关系：核读 `formal_math/ChanTest/Closeout2322Witnesses.lean:484-548`，`thm_returnUnderBudget_refuted_all_deadlines` 用 `overshootModel`（轨道 `0, 3, 0, 3, ...`，核 `[1, 2]`）对一切期限否证 `ChanDyn.ReturnUnderBudgetStmt`，同模型满足越沿正例 `thm_overshoot_satisfies_crossing`。二者放在一起不矛盾的直接原因就是 `core_hit_in_closed_window` 附加了窗口内步长不超过核宽的 `hstep` 前提，而 `overshootModel` 单步跳幅 `3 > 1 = 2 - 1`，不满足 `hstep`。

### 1.6 第 4 点详析：平凡战术探针

探针脚本 `scripts/Probes6.lean`（引入 `Aesop` 以确保 6 个战术均真实执行，而非报错未知战术）对替换与追加的 6 条陈述依次单独尝试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，共 36 次尝试，以 `lake env lean -DmaxErrors=10000` 运行（完整日志 `logs/probes6.log`）。结果：36 次全部报错，0 条被任何单一平凡战术闭合，无超时或心跳错误。

| 陈述 | `rfl` | `decide` | `simp` | `omega` | `grind` | `aesop` |
|---|---|---|---|---|---|---|
| `exists_efficient_identical_market_for_path` | 败 | 败 | 败 | 败 | 败 | 败 |
| `efficientPriceMarket_exists_value` | 败 | 败 | 败 | 败 | 败 | 败 |
| `core_hit_in_closed_window` | 败 | 败 | 败 | 败 | 败 | 败 |
| `macd_dif_dea_le_at_top_of_inertia` | 败 | 败 | 败 | 败 | 败 | 败 |
| `price_rises_of_dea_gt_of_inertia` | 败 | 败 | 败 | 败 | 败 | 败 |
| `green_bar_before_top_of_dea_gt_of_inertia` | 败 | 败 | 败 | 败 | 败 | 败 |

### 1.7 第 5 点：阻断清单与替换签名

按封闭阻断清单（有反例、前提不可满足、与票面对应项意思不符、类型检查不过）逐条核对：6 条替换与追加陈述均为 **0 阻断**，无须替换签名。

## 2. 第二件：合稿清单

1. **`Fm51Stmts.lean`**（命名空间 `Chan.Proofs.HypothesesBasics`，共 27 条 `theorem … := by sorry` 与 11 个辅助定义）：
   - 以修订件 `Fm51Stmts.revised.lean` 为准（第 1 件零阻断，无须改签）。
   - 与起草稿 `Fm51Stmts.draft.lean` 逐行 diff 核对（`logs/diff_stmts.log`，132 行）：仅改动 1 行导入（`public import Chan.Proxy.Macd`）、1 处 `open`（追加 `Chan.Proxy`）、替换 1 条陈述（`exists_inefficient_identical_market_for_path` 改为 `exists_efficient_identical_market_for_path`）、删除 3 条陈述（`path_prop_iff_of_efficient_nonIdentical`、`path_prop_iff_of_fixed_lastTradeValue_nonIdentical`、`nonIdenticalTrading_constrains_no_path`）、新增 2 个辅助定义（`closedWindow`、`stdMacd`）与 5 条陈述（`efficientPriceMarket_exists_value`、`core_hit_in_closed_window`、`macd_dif_dea_le_at_top_of_inertia`、`price_rises_of_dea_gt_of_inertia`、`green_bar_before_top_of_dea_gt_of_inertia`）。其余 21 条陈述、9 个原有辅助定义及所有原有文档串一字未改。
   - 在基线 `2663371682bef0190d9b2f47372d38bd724701f3` 上 `lake env lean Fm51Stmts.lean` 退出码 0，仅报 27 条 `declaration uses sorry` 警告（`logs/final_typecheck_stmts.log`）。
2. **`Fm51Witnesses.lean`**（命名空间 `ChanTest.HypothesesWitnesses`，共 22 条内核见证）：
   - 以修订件 `Fm51Witnesses.revised.lean` 为准；按任务书规定不改动文档串（另有文字预审）。
   - 与起草稿 `Fm51Witnesses.draft.lean` 逐行 diff 核对（`logs/diff_witnesses.log`，57 行）：仅新增 1 行导入（`public import Chan.Proxy.Macd`）与末尾一节（`open Chan.Proxy`、2 个辅助定义 `stdMacdLocal` 与 `caseFPath`、2 条见证 `wit_inertia_constants_closed_form` 与 `wit_inertia_bounds_fail_without_inertia`）。原有 20 条见证与文档串一字未改。
   - 在基线 `2663371682bef0190d9b2f47372d38bd724701f3` 上 `lake env lean -DwarningAsError=true Fm51Witnesses.lean` 退出码 0、0 警告（`logs/final_typecheck_witnesses.log`）；追加 22 条 `#print axioms` 重编通过，全部 22 条见证仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`（`logs/kernel_witnesses_revised.log`）。
3. **禁用构造扫描**：对合稿两份 `.lean` 文件检索 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`、`#eval`，均为 0 命中。

## 3. 观察

1. **`caseFPath` 在 `i = 7` 存在第二处惯性违例（文字预审须修正文档串）**：反例先行报告与 `Fm51Witnesses.lean:906-907` 文档串称 `caseFPath`「只有见顶那一步违反惯性」，实际 `caseFPath` 在 `i = 7`（`5971, 5963, 5963`）处有二阶差分 `+8`，同样违反 `|d2| ≤ 1`。Lean 定理自身只断言 `∀ i < 2, |d2(i)| ≤ 1` 与 `¬ InertiaHyp caseFPath 1`，内核仍完全成立；建议文字预审修正该文档串，或在后续证明阶段将 `caseFPath` 尾部改为恒速续跌（`6003 - 8 * (i - 3)`）或逐根减速 1 走平（`-8, -7, ..., 0`），使全自然数域上确仅 `i = 2` 违反惯性。
2. **`wit_inertia_bounds_fail_without_inertia` 对第三条界的覆盖区间偏窄**：该见证只证到 `∀ u ≤ 3, 0 ≤ hist_u`，且 `DEA_2 ≈ 114.00 < 161`，因此只能取 `s = t = 3` 令 `(3, 3]` 真空为空来使第三条界失效。实算显示 `caseFPath` 在 `t = 4` 仍有 `P_5 = 5987 ≤ 5995 = P_4` 且 `hist_4 ≈ 1357.55 > 0`，若将见证上界扩至 `u ≤ 4` 并补 `caseFPath 5 ≤ caseFPath 4`，即可在非空区间 `(3, 4]` 上见证第三条界失效。
3. **`core_hit_in_closed_window` 尚缺 Lean 内核级联合前提见证**：`Fm51Witnesses.lean` 末尾的 `wit_stmts_premises_part2` 只对纯组合引理 `core_hit_in_window_of_step_le_width` 给了 `gentleReturnPath`，未把 `he`、`hp`、`hout`、`hstep` 在同一个 `DynamicsInputs` 上联合证出。本工位已在 Python 给出显式联合满足实例（`anchor = [3, 5]`、`price = [6, 6, 5, 4, 4, ...]`、`budget = 1`、`strength = 1`、`closedWindow = 2`），证明阶段可顺手补入见证。
4. **第三条界 `u ≤ t` 与 `u < t` 的细化关系**：在一般前提 `s ≤ t ∧ DEA_s > 161a ∧ P_{t+1} ≤ P_t` 下，`u ≤ t` 不可改为 `u < t`（见 `t = 160, s = 159` 例）；但若额外要求 `hist_s ≥ 0`（即 `s` 处尚未翻绿，如真正的红柱峰值之后），由 `max DIF_{t-k} = (133 + 7k)a` 可知 `DIF_s ≥ DEA_s > 161a` 会迫使 `t - s ≥ 5` 且 `DIF_{t-4} ≤ 161a`，从而绿柱必严格出现在 `t - 4` 或更早。
5. **DIF 峰值变体（`DIF_s > 133a`）的 LP 上界**：在 `t ≤ 160` 线性规划中，保持 `(s, t]` 全程无绿柱时 `DIF_s` 至多约 `68.84a`，远小于 `133a`，支持「该变体大概率为真但不适合无初等证明直接冻结」的判断。

## 4. 交付文件与 SHA-256

目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm51/`

| SHA-256 | 文件 |
|---|---|
| `da0a27978c00d91d239e0e4b61e9f5137064fad6ec3e077c0dead423a6806e9f` | `Fm51Stmts.lean` |
| `9b6e47193fff434b48e40003c8f4b92d00017e86aec4bcd85ad62ae4d65c12fc` | `Fm51Witnesses.lean` |
| `2bef60ab6cb592bcc6892862b4c950bfd86d4bba9a2ed1ff08e78569e7767d09` | `scripts/Probes6.lean` |
| `f67c701669306ec60c0242d7e0e2561af60c3511ab5e689f3033d2de0b018c4b` | `scripts/build_deps.sh` |
| `f0471aa0db3ce3b1c210c44d1eb8135670ac93ecb3b79c72a71fd70de52436c4` | `scripts/check_dif_variant.py` |
| `7d4f011356313aff31f9ee9babd2ee9d525e070afc42c63e3fc23e8bfa1b4178` | `scripts/fetch_inputs.sh` |
| `8bc48cda3ccd5a2c3e348ca128f54f453dc7a463d9936baeec4792f49a79ee6f` | `scripts/finalize_and_cleanup.sh` |
| `028e8819799ba28764bfe22011470bb6c33eae0f8c48af7c505960835f62c4a9` | `scripts/run_lean_checks.sh` |
| `35fbd0109d12f75317b00aabd584f28eae957fbbbb871405b4c6afb4b8ea8936` | `scripts/setup_orb_repo.sh` |
| `52285a22b61cc5967e5e2d0b0ceb4af0f292857e112dd2729173929683e157a2` | `scripts/verify_fm51_independent.py` |
| `d5583785657ac44523c14b6f5cdd00f5c76cf4bae89c2fbb8adc7d34a3905425` | `logs/build_deps.log` |
| `f2a75b1c1497226e26882e69d853a85fe5e244df2db18d9c0962fc9c019d69d6` | `logs/check_dif_variant.log` |
| `c94f9eddbd993a321da39b15bd6847c0618e181e2d2616106751c7baf4f06c0f` | `logs/diff_stmts.log` |
| `22c39b6d16a59591782e45a2bd7ee67229c508122672eea0064442b75486922f` | `logs/diff_witnesses.log` |
| `281385f673a690c93faafbe4eeb77436a706fc3d4609364630847d117b11607e` | `logs/final_typecheck_stmts.log` |
| `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | `logs/final_typecheck_witnesses.log` |
| `7ace70a2650f619e8f20a7f5d071df7313ee291187d73048470f9a3f1b45a629` | `logs/kernel_witnesses_revised.log` |
| `b9d58362771ee7e043008664104e5149eb82ce6717981159db2ddbec081360af` | `logs/probes6.log` |
| `777e4c23f0c09aef42aaa723686587558022343de09617bc0fb7c49f141733f4` | `logs/typecheck_stmts_revised.log` |
| `d839105294e5e649bad564f5d26ac127f9515fe3ed1d958b58dc1fa40408ae0f` | `logs/verify_fm51_independent.log` |
