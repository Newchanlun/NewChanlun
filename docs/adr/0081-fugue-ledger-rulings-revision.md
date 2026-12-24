# ADR 0081：多空双开与多重赋格五项账本裁定的拟议修订（草案 R2）

> 正本：本文件是对 [ADR 0010](0010-chong-persistent-operating-unit.md)、[ADR 0013](0013-partition-machine-bidirectional-form.md)、[ADR 0014](0014-intra-chong-unidirectional-inter-chong-no-arbitration.md) 与 [ADR 0017](0017-chong-quantity-numerator-shortdiff-amplitude.md) 中五项账本裁定的**拟议修订草案**。
> 最后裁定：[#2824](https://github.com/Newchanlun/NewChanlun/issues/2824)（2026-12-23，P 类草案，**待补齐跨家族数学盲审与用户批复后方可转正生效**）
> 受影响代码清单：本 PR 为纯文档草案与非破坏性指针，不改动生产代码；亦不改动既有 `ADR 0040 / 0043 / 0049` 已签政策（如需变更政策须另立票签署）。

**日期**：2026-12-23（R2 返修）
**状态**：拟议（Draft P 类草案；既有 ADR 原文一字不删，仅追加指向本草案的拟议订正指针）
**驱动票**：[#2824](https://github.com/Newchanlun/NewChanlun/issues/2824)
**基线**：`origin/main` `c7dde3877a`

## 证据身份与治理边界（依 ADR 0080 与工程保障）

依 [ADR 0080](0080-math-program-two-speed-research.md) 与[工程保障](../math-program/ASSURANCE.md) §2.2 / §3.1，隔离研究环境产出的 Lean 定理属于推论层研究结果，**不得绕过跨家族数学盲审直接作为主干教义或生效 ADR 依据**。本草案严格区分三层身份：

1. **隔离研究核验结果**（当前状态：`kernel: general`、`independent_replays: 1`（最小脚本 `mini ok 11304`）、`semantic_reviewed: false` —— **尚未完成跨模型家族数学盲审**）：
   - `K4.Flow63` / `Flow63Fugue.lean`（1,118 行，91 定理，SHA-256 `048c56913e24a26893612c4d4e82e12c56f8896b6eb51277559c67feead65425`）
   - `K4.Flow63` / `Flow63Hoard.lean`（1,890 行，120 定理，SHA-256 `aa9e425ac752ce869eec5022b5fafdf94bc584cf15325a5ab736fe0dc3d18459`）
   - `K4.Flow63` / `Flow63Return.lean`（743 行，46 定理，SHA-256 `53f927a1b507267cbff1472977514189394185ba8298d6ef10d359416d30f989`）
   - 验收记录 `Spindle3763`（Lean 4.36.0，3/3 OK，257 项声明、`complete = True` 3/3，公理并集 `{Classical.choice, Quot.sound, propext}`，零 error / warning / `sorryAx`）；另含精确有理数验算 805,679 条断言（0 失败）、9,833,081 次严格除法检查及 23/23 变异测试。
2. **主干已签依据**：本草案中涉及既有语义、场所状态与政策的判断，均直接引用主干 `ADR 0021 / 0028 / 0040 / 0043 / 0049 / 0080`、[.chanlun/definitions/sanjieduan.md](../../.chanlun/definitions/sanjieduan.md) 与 `docs/chanlun/text/blog/` 原文。
3. **转正前置门**：本文件从草案转正为生效 ADR 前，必须同时满足：① 完整逐项推理链与前提登记入 [#2824](https://github.com/Newchanlun/NewChanlun/issues/2824)；② 按[工程保障](../math-program/ASSURANCE.md) §2.2 完成跨模型家族非作者数学盲审；③ PR 交付独审通过；④ 用户显式批复。

## 拟议裁决总览

| # | 对象 | 拟议裁决 | 身份与溯源变更 |
|---|---|---|---|
| 一 | [ADR 0014](0014-intra-chong-unidirectional-inter-chong-no-arbitration.md) 裁定一：重内不穿零 | **推翻**旧必然性推导，改为可选工程约束 | `[新缠论:推论]` → `[新缠论:选择]` |
| 二 | [ADR 0014](0014-intra-chong-unidirectional-inter-chong-no-arbitration.md) 裁定二 + [ADR 0013](0013-partition-machine-bidirectional-form.md) 裁定一：逐重全额隔离与不仲裁 | **修正**模型域下的储备公式与 Netting 有效域 | `[新缠论:推论]`（限定模型前提） |
| 三 | [ADR 0013](0013-partition-machine-bidirectional-form.md) 裁定三：空头绝无第三相 | **推翻**方向性表述，改按追索制度判定并保留操作禁令 | `[新缠论:推论]`（不改现行三阶段禁止项） |
| 四 | [ADR 0017](0017-chong-quantity-numerator-shortdiff-amplitude.md) 裁定一、六：一次满仓 + 固定 `w(d)` | **修正**弱支配/安全上限/回补下界与四量分层 | `[新缠论:选择]`（不改 ADR 0043/0049 冻结政策） |
| 五 | [ADR 0013](0013-partition-machine-bidirectional-form.md) 裁定一：净额等价与 TV 分解 | **修正**费用前提、跳空截断与 TV 重叠表述 | `[新缠论:推论]`（补齐完整前提） |
| 附 | [ADR 0010](0010-chong-persistent-operating-unit.md)：重 = `⟨S, ℓ, Q⟩` | **保留**记账单位，明示 Netting 物理边界 | 不变 |

---

## 裁定明细

### 一、拟推翻 ADR 0014 裁定一「重内不穿零」的必然性推导（`[新缠论:选择]`）

**研究核验结果**（`Flow63Fugue`：`turnover_split`、`fill_components`、`fixed_fee_gap`、`capital_subadditive`、`capital_unbounded`、`reversal_10_21`、`reversal_liquidation`、`jump_gap`、`jump_recoursed`、`jump_exact`、`gap_10_0`）：

1. 任给带符号目标仓位路径 `x_t`，拆为多空两条非负单向账 `u = x⁺` 与 `v = (-x)⁺`，因 `u` 随 `x` 不减、`v` 随 `x` 不增且 `u·v = 0`，有 `|Δx| = |Δu| + |Δv|`；成交额、比例手续费、点差、资金费与盯市损益逐笔相等。拆账唯一多付的是每单固定费 `τ × 穿零次数`。
2. 全程不被追保所需资金满足次可加 `K_单账 ≤ K_多 + K_空`，且比值无上界。见证：`100` 做多、`110` 反手、`105` 平（维持保证金率 `1/10`），单账需 `10`，两账需 `21`；总资金 `20`、维持保证金率 `1/20`、路径 `100 → 90.5 → 105 → 95` 时，拆成 `10 + 10` 会使多头在 `90.5` 被强平，终值仅 `20.5`，而单账终值 `35`（差额 `14.5`）。
3. **适用边界订正**：`jump_gap` 与 `jump_recoursed` 比较的是**无中途强平分叉的同一组未截断期末权益**；在此前提下，拆账相对单账的差额 `Σ(-E_k)⁺ - (-ΣE_k)⁺` 完全来自无追索截断（例：`10 + 10` 遇跳空 `20` 时拆账剩 `10`、单账剩 `0`），有追索时恒为 `0`。**若允许中途强平分叉**，拆账还可产生被动早止损效应（反例：总资金 `20` 拆为 `10 + 10`、`m = 1/20`、多 `1` 份、路径 `100 → 90.5 → 85`，双方均无穿仓，拆账在 `90.5` 被强平后剩 `10.5`，单账在 `85` 仍满足维持要求、终值 `5`）。因此不能把「无追索截断」表述成所有路径上拆账唯一可能的好处。

**旧依据核查**：

- 「一份筹码一个持仓状态」仅排除同一时刻同时持多与持空，不排除先 `+Q` 后 `-Q`。
- [第 26 课 `:34`](../chanlun/text/blog/026-第26课.md)（正文界 `:40`）「绝对不加仓，一开始就买够」只给出上界；下界 `0` 来自现货不能卖空，非双向市场必然规律。
- [第 44 课 `:48`](../chanlun/text/blog/044-第44课.md)（正文界 `:66`）「你不可能按30分钟操作，而一见到1分钟顶背驰就全部扔掉，这就变成按1分钟级别操作了」约束的是子级信号越权，不禁止本级结构证书翻向。

**拟议口径**：子级短差仍在 `[0, 本声部开局量]` 内进出，不许子级信号越权翻向；「重内不穿零」拟由 `[新缠论:推论]` 降格为可选工程约束 `[新缠论:选择]`。若工程上拟允许本级结构证书翻向时以单笔物理净额单穿零，**必须完整保留** [ADR 0040 `:19`](0040-funding-signature-and-chong-derivation.md) 的逻辑声部换向必经 `0` 以及 [ADR 0043](0043-chong-reversal-account-continuity.md) 裁定四全部开局门控（读取 `#1590/voice-open-funding` 政策、`open_available` 资金截断、`quantity_zero` 拒发、缺政策输出 `AwaitingPolicy` 停机），不能简化为「成交后补拆两行」。

### 二、拟修正 ADR 0014 裁定二 + ADR 0013 裁定一「逐重全额隔离与不仲裁」

**研究核验结果**（`Flow63Fugue`：`buffers_order`、`local_to_global`、`remaining_accounts_safe`、`fragmentation_iff`、`liquidation_order`、`hedge_band`、`needle_14_20`、`same_side_call`、`reserve_sufficient`、`reserve_attained`、`reserve_iff`、`reserve_is_least`、`reserve_infimum`、`deployable_slice`、`capital_50_46_0`、`exit_externality`）：

1. 首次强平时刻恒满足 `逐仓 ≤ 合并毛额 ≤ 净额`。逐仓碎片化误杀当且仅当 `min s_k < 0 ≤ Σ s_k`；对冲对的逐仓存活带为 `[(e - M/Q)/μ, (e + M/Q)/(2 - μ)]`。见证：成本 `100`、保证金 `10`、`100 → 94 → 100` 插针后，逐仓剩 `14` 而合并剩 `20`；同向两重（`A@100`、`B@90`、各 `10` 保证金、现价 `94`）同样触发单重误杀而合并存活。
2. **区间风险模型域**：在 `Corridor` 模型假设下（价格与持仓非负、`0 ≤ m ≤ 1`、固定初始毛仓 `X⁺/X⁻`、仅允许离场而不翻向、不额外计入交易与持有费用），价格在 `[p_lo, p_hi]` 内任意波动且各重随时自行离场而不设仲裁人时，净额账所需区间风险覆盖额的下确界（同时可达）恰为：
   `R = X⁺(p₀ - p_lo) + X⁻(p_hi - p₀) + m · max(p_lo X⁺, p_hi X⁻)`
   其中 `m = 1 - μ` 为维持保证金率。逐重全额区间风险覆盖额 `isolated` 比 `R` 恰好多出 `m · min(p_lo X⁺, p_hi X⁻)`（仅在同模型下对应可释放差额）。见证：`±1` 两重、区间 `[80, 120]`、`m = 1/20` 时，`isolated = 50`，`R = 46`，协调同平需 `0`。**注意**：`isolated` 是区间风险覆盖额，不等同旧 `ADR 0014` 中的 `posted = Σ n_k / L_max_k` 或已签授信责任。
3. **充分性与外部性**：各重各自交足自身 `E_k ≥ m·p·|x_k|` 是保证所有剩余子集（含单重）安全的**充分条件**（`remaining_accounts_safe`；若写充要须量化全部非空剩余子集）。见证：净额池只剩 `4` 元时多空各 `1` 份安全；一旦空头重自行离场，物理净仓由 `0` 增至 `+1`，维持保证金要求立即升至 `5` 元导致多头重被强平。

**拟议口径**：

1. 在上述 `Corridor` 模型假设满足时，才可将可释放差额精确记为 `m · min(p_lo X⁺, p_hi X⁻)`；涉及真实授信/保证金计提仍须按已签 `posted` 与费用/持有费另核。
2. 净额为零的 `+1 / −1` 两重中，空头退出会使物理净仓由 `0` 升为 `+1`（增加净敞口而非减仓）。因此 Netting 物理账下的虚拟逐仓状态变动必须同步到真实物理仓位并**重新核验净敞口与授信责任**，不得停留在只读旁路；在物理场所逐仓隔离实测通过前，不得宣称「物理防连坐」。

### 三、拟推翻 ADR 0013 裁定三「空头绝无第三相」的方向性表述（保留操作禁令与三阶段限制）

**研究核验结果**（`Flow63Fugue`：`floor_kept`、`floor_every_prefix`、`short_100_1250`、`clawback_iff`、`clawback_breaks`、`long_capital_floor`、`cash_long_safe`、`short_call_iff`、`finite_short_called`、`cash_short_ceiling`）：

1. **逐仓无追索且利润已隔离**：记 `S_总` 为**扣除本笔保证金 `M` 之前**的隔离池总额（`P ≤ S_总`），每次只取 `M ≤ S_总 - P` 开新逐仓，无追索保证收回 `w ≥ 0`，则每一步前缀均满足 `P ≤ 池余额`（`floor_kept` / `floor_every_prefix`），与多空方向、跳空及价格是否趋向无穷均无关。见证：`S_总 = 160`、本金 `P = 100`、取利润 `M = 60` 在 `e = 60` 处再空 `q = 3/2` 张，价格冲到 `1000` 时无追索净值仍稳守 `100`，有追索则跌至 `-1250`。
2. **可追索 / 合并 / 净额**：记 `S_余` 为**不含本笔保证金 `M`** 的已分离剩余余额（上例中 `S_余 = S_总 - M = 100`），当 `q > 0` 时破本充要条件为 `p > e + (S_余 + M - P)/q`（`clawback_iff`；上例代入 `S_余 = 100, M = 60, P = 100, e = 60, q = 3/2` 得 `p > 100`）。对任何有限余额都存在有限正价击穿本金。
3. **对照：全额现金多头**：在同时满足「另存隔离余额 `S ≥ P`、`q ≥ 0`、`m ≤ 1`、`p ≥ 0`」时（`cash_long_safe`），全额现金多头既不破本也不被强平；单靠全额现金买入本身并不能防止已投入本金亏损。
4. **真正不对称之处**：空头在任意有限保证金下，当 `q > 0、m ≥ 0` 且 `p > (e + M/q)/(1 + m)` 时必被强平（`short_call_iff` / `finite_short_called`）；但「能否守住本金不破」取决于**追索制度**而非方向。

**旧依据与现行正本核查**：

- [ADR 0013](0013-partition-machine-bidirectional-form.md) 裁定三论证退本金时依赖「逐仓使损失有界于保证金」，论证无第三相时又回到可追索逻辑，两处使用了不同制度。
- [ADR 0013](0013-partition-machine-bidirectional-form.md) 援引 [第 15 课 `:956`](../chanlun/text/blog/015-第15课.md)（正文界 `:48`，`:954` 指 `038004` 五粮液认沽）——**该行属界后作者答疑，非正文**（旧 ADR 0013 误标为正文，拟一并订正归属）。
- `floor_every_prefix` 仅证明隔离本金不变量，**不修改** [ADR 0043 `:29–35`](0043-chong-reversal-account-continuity.md) 与[三阶段正本 `:32–36`](../../.chanlun/definitions/sanjieduan.md) 现行「空头事件不得将 `TStage` latch 推进到 `EarningShares`」的规则。
- **场所状态核查**：[ADR 0021](0021-venue-selection-deferred.md) 明写生产场所未定，[ADR 0028](0028-first-capability-verification-profile.md) 仅确认测试网 Netting 且不能证明强平追索行为。当前**并无证据**证明目标执行场所「可追索」，同样**尚未证实**「逐仓无追索及利润隔离」。

**拟议口径**：理论上第三相本金下限改按追索制度判定；实操上继续保留「空头暂不进第三相」的现行禁令，理由修订为「**当前尚未在目标执行场所实测证实逐仓无追索及利润隔离**」，且不修改 `ADR 0043` / `sanjieduan.md` 关于 `EarningShares` 的现有规则。

### 四、拟修正 ADR 0017 裁定一与裁定六「一次满仓 + 固定 `w(d)`」（不改既有冻结政策）

**研究核验结果**（`Flow63Fugue`：`lump_minus_ladder`、`ladder_gap`、`lump_beats_all_iff`、`borrow_lump_iff`、`safe_lump_iff`、`cliff_15_495_65_75`、`fraction_affine`、`fixed_fraction_dominated`、`rebuy_iff`、`rebuy_56_49`、`usable_iff`、`basis_mismatch`、`basis_exact_iff`、`capacity_111_320`）：

1. **弱支配**：固定正总量 `Q > 0`、`1 + φ > 0` 且允许整批放在任一候选报价时，一次满仓**不劣于**一切分批（`ladderValue ≤ lumpValue`）当且仅当首价不高于此后一切报价（首价与后价相等可打平；借钱买时比较对象换成 `p₀(1+r)^t`）。
2. **断崖安全上限**：零息且无后备现金、两个分母严格为正（`(1-λ)p₀ > 0` 且 `p₀ - μ p_min > 0`）、且 `p_min` 为报价序列实际最小值时，满仓安全充要条件为 `Q ≤ min(K/((1-λ)p₀), K/(p₀ - μ p_min))`（`safe_lump_iff`）。见证：`K = 35`、`λ = 7/10`、`μ = 4/5`、路径 `100 → 80 → 130`，满仓整仓强平终值 `15`，只平到合规 `495/8 = 61.875`，不强平 `65`，对半加仓 `75`。若将未知的未来最低价替换为「结构失效价留跳空余量」，属另行提出的风控选择（`[新缠论:选择]`）。
3. **固定比例内部点结论**：单次短差损益对比例 `w` 是一次函数；仅在 **`Q > 0`、`0 < w < cap` 且净价差非零** 时，固定 `w` 必被 `0` 或满档 `cap` 严格支配（正价差时满档 `cap` 本身即为最优，不可写「从不逐路最优」）。
4. **杠杆同量回补可行下界**：`rebuy_iff` 在 `λ p_l Q ≥ 0` 下给出 `D ≤ λ p_l Q + w Q(p_h - p_l)`；当 `Q > 0` 且 `p_h > p_l` 时，这是关于 `w` 的**下限**：
   `w ≥ (D - λ p_l Q) / (Q(p_h - p_l))`
   见证：`D = 65`、`100 → 70`、`λ = 7/10`、`Q = 1`，要求 **`w ≥ 8/15`**；`w = 3/10` 落在下界下方（`56 > 49`），故不可行。
5. **容量比基错位**：精确容量比 `C(ℓ-d)/C(ℓ)` 仅在 `Q_amount = C(ℓ)` 时等于 `usableFraction`；当 `Q_amount < C(ℓ)` 时出现基错位。`capacity_111_320` 精确证出 `111/320 = 0.346875 < 347/1000`（后者为已签取整系数，非精确容量比）。

**原文边界核对**：[第 31 课 `:26`](../chanlun/text/blog/031-第31课.md)（正文界 `:32`）确写「留部分机动的资金，例如1/10」，同段亦明写「**一次性买入**」「**投入以后就不能再增加**」；[第 31 课 `:24`](../chanlun/text/blog/031-第31课.md) 允许「不断跌不断买」，但不得脱离 `:26` 读作无限追加许可。

**拟议口径与四量分层（不改既有冻结政策）**：严格区分四个不同维度，避免与 [ADR 0040 `:55–57`](0040-funding-signature-and-chong-derivation.md)（`min(R, C(ℓ))` 为资金金额）、[ADR 0043 `:109–113`](0043-chong-reversal-account-continuity.md)（开局量截断、档量不缩放、禁逐声部重算）及 [ADR 0049 `:24–34`](0049-funding-quantity-and-policy-reference-dimensions.md)（`Q_amount` 与 `Q_units` 分维及版本内冻结 `⌊Q_units × 347/1000⌋`）冲突：

1. 数学容量上界：`min(1, C(ℓ-d)/Q_amount)`（金额域研究界）；
2. 现行冻结档量：`⌊Q_units × 347/1000⌋`（**本草案不修改 `ADR 0043 / 0049` 版本内冻结政策**；如需变更另开政策票）；
3. 实际开局截断区间：`[0, 本声部开局量]`；
4. 杠杆同量回补可行**下界**：`w ≥ (D - λ p_l Q)/(Q(p_h - p_l))`（`p_h > p_l`、`Q > 0`）。

### 五、拟修正 ADR 0013 裁定一「净额等价」与 TV 分解表述

**研究核验结果**（`Flow63Fugue`：`dual_extra`、`holding_overlap`、`dual_difference`、`dual_le`、`dual_path_le`、`dual_equal_iff`、`jump_payoff`、`jump_break_even`、`recourse_jump_net`、`jump_193_40`、`tv_overlap`、`tv_12_14`）：

1. 无强平时双开相对净额的差额恒为 `−Σ(φp + h) · 2 min(|Δu|, |Δv|) · [Δu, Δv 同号] − Σ(f_多 + f_空) · min(u, v)`。在**单位交易成本 `φp + h ≥ 0` 且双边持有费之和 `f_多 + f_空 ≥ 0`** 前提下成立 `双开 ≤ 净额`（`dual_le` / `dual_path_le`）；若进一步满足 **`φp + h > 0`**（`dual_equal_iff`），取等当且仅当两腿从不同向同刻成交，且凡出现正持仓重叠 `min(u, v) > 0` 之拍双边持有费之和为 `0`（仅当 `f_多 + f_空 > 0` **且**存在 `min(u, v) > 0` 时双开严格更贵）。
2. 逐仓无追索且每腿保证金 `M ≥ 0`、`Q > 0` 遇下跳 `J ≥ 0` 时，相对净额空仓的跳空净得（`jump_payoff`）为 **`max(0, QJ - M) - 摩擦`**。当 `摩擦 ≥ 0` 时，**严格盈利**充要条件为 `J > M/Q + 摩擦/Q`（`jump_break_even`）。见证（`M = 5`、`φ = 1/2000`、`h = 1/100`、`Q = 1`）：`100 → 90` 净赚 `193/40 = 4.825`，**零收益临界点为 `J = 10360/2001`**；盈利来自对手或场方穿仓垫付，可追索时恒亏摩擦（`-摩擦`）。
3. 「各层收割 TV 不相交分量」表述失真：细层与粗层分别持 `n_细`、`n_粗` 份且细层多出振幅 `2R` 时，总捕获为 `(n_细 + n_粗) · TV_粗 + 2R · n_细`（粗分量被两层重复计入）。见证：`+3 - 1 + 3`，两层各 `1` 份得 `12`，全压细层得 `14`。多层的真实理由在于容量与成本，而非不重叠 TV。

### 附、ADR 0010 记账单位边界声明

[ADR 0010](0010-chong-persistent-operating-unit.md) 的 `重 = ⟨S, ℓ, Q⟩` 作为持久记账单位原样保留。明示边界：在 Netting 物理账下，「专属筹码」仅具有账面归属与虚拟隔离意义，不自动等于物理防连坐。

---

## 关联研究备注（供后续独立立项，不并入本 ADR 五项修订）

同批隔离研究 `Flow63Hoard.lean` 与 `Flow63Return.lean` 另给出（同样待跨家族数学盲审）：① W1 见证（`12 → 8`、`r = 1/6`、`c₁ = 5`）说明 `r > 0` 时贪心**不保证**最优（并非一切正利率路径均不最优）；② 在固定跌后放款线/维持线、后续零支出等 `Shelf` 前提下，灰带存在严格寿命上界 `T < (1 - λ/μ)/r`；③ 一般 `T` 期接盘表达式 `F_T = ((1+r)^T X₀ + Σ(1+r)^{T-j}c_j - μℓN)/((1+r)^T - μ)` 属有条件的**必要**接盘现金下界，不能无条件当作充要门槛（顶部账户精确值 `F₂₀ ≈ 786.981932045 < 787`，首次严格越过 `787` 为第 `21` 期）。

## 非破坏性与回退

- 本草案仅追加指向本文件的拟议订正指针，不删除既有 ADR 任何历史原文。
- 未完成跨家族数学盲审及用户明确批复前，本文件保持 Draft 状态，不触发任何 Rust、Python 或实盘参数变更。
