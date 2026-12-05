# 票 #2478 非作者独立审计报告

受审对象：`/Volumes/AgentStorage/fm/tmp/fm-pre-2478-dyn/`（入口 `REPORT.md`，作者 gpt-6.2-astra）
审计工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/`
基线固定提交：`Newchanlun/NewChanlun@d30836a667445adfa75ea4193db4a38af032f03f`

## 一、总评

审计结论：**PASS（带限定说明，见 R8 与第三节）**。

经在独立审计目录清产物重编、公理与卫生全检、与固定提交逐字节比对以及补写内核验证脚本 `AuditChecks.lean` 交叉检验，作者的三项核心结论均获 Lean 4.36.0 内核与文本证据支持：

1. `Chan.Hypotheses.DivReturnsToCenterStmt` 未被缩写篡改，`theorem original` 确以主干原类型给出了该命题的完整机器证明，且其结论 `Cross s` 仅由推力衰竭 `Exhaust s` 与一致正回复 `Pull s` 两项即可推出（`drop_four`），其余四项（活性、惯性、`divNow`、最近枢配准）在越沿结论下均属逻辑冗余前件，单删与同删均可证，且并非空真。
2. 推力衰竭与一致正回复两项各自必需，两个反模型（`noBudget`、`noPull`）非退化，余下五项前件均按字面成立且结论永不越沿。
3. 将结论加强为「后续某个离散样本落入闭核」（`Touch` / `DivTouchedCore`）时，即使六项前件全真仍不成立（反模型 `jumping`），与主干 `HISTORY.md:21` 对 B-17 的口径一致。
4. 纸面论证原件（`#2322` 裁定第 7.2 节）、博文四步引文核验与 `.chanlun/definitions/beichi.md` 转述全部属实。

独立审计须重点提示的限定与实质发现：原命题之所以从假设坍缩为与缠论结构解耦的纯算术定理，是因为主干把残余推力定义为价格二阶差分减回复力的恒等式，并由 `ExhaustionHyp` 与 `PullbackHyp` 对整个无限未来路径和全部核外价位施加了极强的全局建模假设（缠师第 33 课原文仅给出定性物理比喻动机，并无对应定量公式）。此外，受审代码未单列起点价格在核外与 `noPull` 对任意正强度的否定定理，且唯一满足两项前件的受审模型 `jumping` 在首步即越沿；审计侧已在 `AuditChecks.lean` 补证了这些断言及一个在核外经历 9 步减速才越沿的多步模型 `paraModel`。

| 清单项目 | 审计判定 | 核心依据 |
|:---|:---|:---|
| R1 重编与卫生 | 支持 | 4 模块零警告重编通过，危险词零命中，27 定理仅用标准三公理，28 个主干文件逐字节一致 |
| R2 命题没有被换掉 | 支持 | 10 项缩写与 `DivReturnsToCenterStmt` 经 `rfl` 定义相等，`original` 精确命中原类型 |
| R3 不是空真 | 支持 | `jumping` 与审计补构多步模型 `paraModel` 见证两项可同时满足且起初在核外，`stays_above` 证 `Cross` 非恒真 |
| R4 四项可删 | 支持 | `drop_live`/`drop_inertia`/`drop_now`/`drop_registration`/`drop_four` 与报告表一致，报告对「可删」限定得当 |
| R5 两项必需 | 支持 | `noBudget`、`noPull` 非退化且五项逐条成定理，`no_finite_budget` 与 `stays_above` 对应报告陈述 |
| R6 落核不成立 | 支持 | `full_jump`、`event_online`、`event_recent`、`bool_jump`、`all_jump_suffixes_miss` 证落核失败，与台账一致 |
| R7 纸证与原文 | 支持 | `#2322` 第 7.2 节出处与逐步对应属实，11 处博文引文四步核验全过，`beichi.md` 转述属实 |
| R8 结果含义（只陈述不裁） | 支持但须加限定 | 主干引用与原文依据事实属实，但须补充受锁模块改制联动面及两项前件属强未来路径建模假设的实质边界 |

## 二、R1 至 R8 逐项审计

### R1 重编与卫生

结论：支持

证据：
1. 环境与磁盘预检：开工前核查 `df -h / /Volumes/AgentStorage`，内置盘可用 9.8 GiB（大于 1.5 GiB），外置盘 `/Volumes/AgentStorage` 可用 89 GiB（大于 6 GiB）。原有中断残留目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/` 已整体清除，重建后仅复制受审目录的 4 个 Lean 源文件（`ChanExplore/B17Cross.lean`、`B17Market.lean`、`B17Models.lean`、`B17Suffix.lean`）与验证脚本（`AuditAxioms.lean`、`run-lean.sh`、`verify.sh`），未复制 `.olean` 或 `.lake` 构建产物；`diff -ru` 确认拷贝与受审目录 `ChanExplore/` 逐字节一致（见 `logs/HYGIENE.log`）。
2. 清产物重编通过：在独立审计目录运行 `bash verify.sh`（沿用 `run-lean.sh` 指定的 Lean 4.36.0 与基座 `/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4`，编译参数 `-j1 -DwarningAsError=true -DautoImplicit=false`），4 个模块全部零警告、零错误通过，详见 `logs/BUILD.log`。
3. 卫生检索零命中：对 `ChanExplore/` 全量正则检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`opaque`、`ofReduceBool`，全部零命中（见 `logs/HYGIENE.log`）。
4. 公理清单核对：4 个模块共声明 27 条 `theorem`（0 条 `lemma`），与 `AuditAxioms.lean` 完全一一对应。独立运行 `AuditAxioms.lean` 证实全部 27 条定理仅依赖 `[propext, Classical.choice, Quot.sound]`，无任何自定义公理或 `Lean.ofReduceBool` / `Lean.trustCompiler`，详见 `logs/AXIOMS.log`。
5. 底层主干文件逐字节一致：通过 `gh api` 拉取固定提交 `Newchanlun/NewChanlun@d30836a667445adfa75ea4193db4a38af032f03f` 的树对象，将基座 `/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4` 中 `Chan/Defs/`（27 文件）与 `Chan/Hypotheses/`（1 文件，合计 28 文件）逐一计算 Git blob SHA 比对，28/28 全部匹配，0 差异（见 `logs/LOCKED_DIFF.log`）。

### R2 命题没有被换掉

结论：支持

证据：
1. 缩写逐项与固定提交 `Chan/Hypotheses/Dynamics.lean:101-114` 核对（`ℚ` 为 `Rat` 的记号，二者定义同一）：
   - `Test`（`B17Cross.lean:9`）：`Chan.Defs.Path.History ℚ → Decomposition ℚ → Dir → Prop`，同 `DivReturnsToCenterStmt` 第二参数 `divNow`。
   - `H s`（`:10`）：`prefixOf s.price (s.onset + 1)`，同 `Dynamics.lean:103` 的 `let h`。
   - `D s`（`:11`）：`(s.readStage s.depth (H s)).val`，同 `:104` 的 `let d`。
   - `Live s`（`:12`）：`LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price`，同 `:105`。
   - `Inertia s`（`:13`）：`InertiaHyp s.price s.accelerationCap`，同 `:106`。
   - `Exhaust s`（`:14`）：`ExhaustionHyp s.residual s.side s.onset s.thrustBudget`，同 `:107`。
   - `Pull s`（`:15`）：`PullbackHyp s.anchor s.restore s.minRestoringForce`，同 `:108`。
   - `Now s q`（`:16`）：`q (H s) (D s) s.side`，同 `:109`。
   - `Registered s`（`:17`）：`∃ z, (D s).recent 0 (D s).steps.length = some z ∧ z.core = s.anchor`，同 `:110`。
   - `Cross s`（`:18-19`）：`∃ t, s.onset < t ∧ match s.side with | .up => s.price t ≤ s.anchor.hi | .down => s.anchor.lo ≤ s.price t`，同 `:111-114`。
   - `Touch s`（`:20`）：作者新增的加强版结论 `∃ t, s.onset < t ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi`，仅用于研究「后续样本落入闭核」，未替换原结论。
2. 内核定义等式核验：审计脚本 `AuditChecks.lean` 通过 `rfl` 证明了 `ChanAudit.B17.r2_stmt_defeq`（`(Live s → Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s) = DivReturnsToCenterStmt s q`）与 `ChanAudit.B17.r2_pinned_body_defeq`（核实基座已编译 `.olean` 中的 `DivReturnsToCenterStmt` 与从 GitHub 固定提交拉取的 `Dynamics.lean:101-114` 字面定义完全相同）。
3. `theorem original` 类型核验：`B17Cross.lean:100` 声明 `theorem original (s : DynamicsInputs) (q : Test) : DivReturnsToCenterStmt s q`，审计定理 `ChanAudit.B17.r2_original_type` 直接将其赋给主干原类型 `∀ (s : DynamicsInputs) (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop), DivReturnsToCenterStmt s q`，未加强前件，未削弱结论。

### R3 不是空真

结论：支持

证据：
1. 同时满足 `Exhaust` 与 `Pull` 且价格起初确在核外的具体模型（内核定理固定）：
   - 受审模型 `jumping`（`market 1 inward`）：审计定理 `ChanAudit.B17.r3_jumping_nontrivial` 在内核固定 `Exhaust jumping ∧ Pull jumping ∧ jumping.anchor.lo < jumping.anchor.hi ∧ jumping.anchor.hi < jumping.price jumping.onset`（`anchor = [3, 5]`，`onset = 8`，`price 1 8 = 8 > 5`）。受审代码在 `full_jump` 中证了 `Exhaust jumping` 与 `Pull jumping`，未单列 `5 < 8` 定理，审计已补证。同时可见 `jumping` 在 `t = 9` 一步即跳至 `1 ≤ 5`，未触发多步核外减速。
   - 审计人另构多步核外减速模型 `paraModel`（`AuditChecks.lean`）：取 `paraPrice t = (12 + 9t - t^2)/2`、`anchor = [3, 5]`、`onset = 0`、`thrustBudget = 0`、`minRestoringForce = 1`。审计定理 `ChanAudit.B17.r3_para_nontrivial` 固定 `Exhaust paraModel ∧ Pull paraModel`，且对 `t = 0..9` 全部严格大于上沿 5（依次为 `6, 10, 13, 15, 16, 16, 15, 13, 10, 6`），在核外经正初速度拉远并多步减速后，至 `t = 10`（`price = 1 ≤ 5`）方才越沿。由此彻底排除两项前件矛盾或仅能在首步平凡满足的可能。
2. `Cross` 不恒真的见证：受审定理 `stays_above (r : ℚ → ℚ) : ¬ Cross (market 6 r)` 及其在 `exhaustion_necessary`（`¬ Cross noBudget`）与 `pullback_necessary`（`¬ Cross noPull`）中的实例（审计汇总于 `ChanAudit.B17.r3_cross_not_tautology`）。在 `market 6 r` 上，对任意 `t > 8`，`price 6 t ∈ {6, 7}` 恒大于 `5`。
3. 时刻严格晚于背驰起点：`Cross s` 与主干 `Dynamics.lean:111` 均为 `∃ t, s.onset < t ∧ ...`，`scalar_cross` 结论为 `∃ n : ℕ, 0 < n ∧ x n ≤ edge`，`drop_four` 取 `t = s.onset + n`，由 `0 < n` 严格保证 `s.onset < t`（`t ≥ s.onset + 1`），不允许取起点时刻 `s.onset`。
4. `scalar_cross` 的 `step` 推导及主干定义细节审视：
   - 推导链路（上行，下行取负完全对称）：主干 `Dynamics.lean:84-86` 将残余推力定义为 `s.residual t = (s.price (t+2) - s.price (t+1)) - (s.price (t+1) - s.price t) - s.restore (s.price (t+1))`，因此二阶差分恒等于 `s.residual t + s.restore (s.price (t+1))`。当 `s.anchor.hi < s.price (s.onset + i + 1)` 时，`Pull` 给出 `s.restore (s.price (s.onset + i + 1)) ≤ -c`（`c = s.minRestoringForce > 0`），结合 `f i ≤ max 0 (f i)` 即得 `step`：`(x (i+2) - x (i+1)) - (x (i+1) - x i) ≤ max 0 (f i) - c`。`Exhaust` 的第 2 分量直接给出 `budget`（第 1 分量 `0 ≤ budget` 未单独使用，因 `budget 0` 已蕴含之）。
   - 主干定义细节是否让命题变弱：不存在令命题空真的退化漏洞，但有三项关键建模特征决定了该证明为何能独立成立：其一，`residual` 由价格轨迹与回复力倒算定义，运动方程是定义恒等式，加上 `Exhaust` 对整个无限未来施加以全局常数 `B` 为上界的推力总预算、`Pull` 对全部核外价位施加一致正回复下界 `c > 0`，这两项前件本身已强到在核外强制速度线性递减至负无穷；其二，结论核沿取闭（`≤ anchor.hi` / `≥ anchor.lo`）与 `Pull` 作用在严格核外（`anchor.hi < p` / `p < anchor.lo`）精确互补，并非平凡化放水（若 `Pull` 不覆盖边界而结论改为严格不等式，常值停在核沿的路径就会构成反例）；其三，原命题未要求 `s.price s.onset` 或 `s.price (s.onset + 1)` 在核外（若 `s.price (s.onset + 1)` 已在核内或越沿侧，则 `t = s.onset + 1` 立刻满足），但当其确在核外时 `scalar_cross` 仍给出非平凡证明。

### R4 四项可删

结论：支持

证据：
1. 五条定理陈述与报告表格（`REPORT.md:7-13`）逐项一致：
   - `drop_live`（`B17Cross.lean:84-86`）：`Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s`，对应删去 `LivenessHyp`。
   - `drop_inertia`（`B17Cross.lean:88-90`）：`Live s → Exhaust s → Pull s → Now s q → Registered s → Cross s`，对应删去 `InertiaHyp`。
   - `drop_now`（`B17Cross.lean:92-94`）：`Live s → Inertia s → Exhaust s → Pull s → Registered s → Cross s`，对应删去 `divNow h d s.side`（删去后不再需要 `q`）。
   - `drop_registration`（`B17Cross.lean:96-98`）：`Live s → Inertia s → Exhaust s → Pull s → Now s q → Cross s`，对应删去最近枢配准。
   - `drop_four`（`B17Cross.lean:55`）：`Exhaust s → Pull s → Cross s`，对应四项同时去掉。
   四条单删定理与 `original` 均直接调用 `drop_four`。
2. 「可删」的准确含义与报告分寸：
   - 「可删」在逻辑上严格指：以 `Cross s` 为结论时，删去上述任一项或同时删去全部四项，余下前件仍可推出 `Cross s`。
   - 报告没有说过头：`REPORT.md:15` 明确限定「这里的『可删』说的是动力学定理的逻辑前件。若要把结论读成『这一次已识别的背驰，回到它自己的最后一个中枢』，还得说明确有背驰、锚定的是哪个枢。建议把两项前件的越沿定理作为数学依据，保留业务入口表达事件与目标的身份。本票没有改受锁声明」；`REPORT.md:218` 亦明示 `drop_four` 不推出业务布尔查询 `confirmedBy` 为真。

### R5 两项必需

结论：支持

证据：
1. 两个反模型非退化核查：
   - `noBudget = market 6 inward` 与 `noPull = market 6 wrong` 共用 9 个观测样本前缀 `obs = [5,2,4,1,7,2,5,3,8]`（非空；底层 `price low : InfPath Rat` 为无限序列），锚定闭核 `anchor = [3, 5]`（宽度 2，非退化；`event_data` 固定 `newZ.core.lo = 3 ∧ newZ.core.hi = 5`，审计定理 `r5_models_nondegenerate` 固定 `anchor.lo < anchor.hi`）。
   - 起点价格确在核外：`onset = 8`，`price 6 8 = 8 > 5 = anchor.hi`（受审代码未单列此不等式定理，审计定理 `ChanAudit.B17.r5_models_nondegenerate` 已在内核固定 `noBudget.anchor.hi < noBudget.price noBudget.onset` 与 `noPull.anchor.hi < noPull.price noPull.onset`）。
   - 结构与信号非退化：`stage []` 含 7 个已完成段、1 个已完成块 `firstBlock []`、2 个中枢 `[oldZ, newZ]`（`event_data`）；`signal` 调用主干真实在线判定 `DivOnline`（`ConsolDivEntry` 严格模式为真，`event_online`），非恒真占位符。需要说明的是，`reader` 在 `t > 8` 后直接将相邻原始价格段追加至 `steps` 尾端而不继续动态切块，`analyse` 仅在 `(0, obs)` 返回 `some eventFrame`；这完全符合主干 `Decomposition`、`StageReader`、`LivenessHyp` 与 `DivOnline` 的全部字面定义。
2. `noBudget`（删推力衰竭，留其余五项）逐项定理支持（汇总于 `exhaustion_necessary`，`B17Models.lean:141-147`）：
   - `Live noBudget`：`market_live 6 inward (by decide)`
   - `Inertia noBudget`：`market_inertia 6 inward (by decide) (by decide)`
   - `Pull noBudget`：`inward_pull 6`
   - `Now noBudget signal`：`(signal_and_registration 6 inward).1`
   - `Registered noBudget`：`(signal_and_registration 6 inward).2`
   - `¬ Exhaust noBudget`：`no_finite_budget 1`
   - 「任何有限预算都不够」由 `no_finite_budget (B : ℚ) : ¬ ExhaustionHyp noBudget.residual .up 8 B`（`B17Models.lean:130-139`）支持（自时刻 8 起残余依次为 `15, 14, 10, 14, 10, ...`，各项均不少于 1，前缀和无界）。
   - 「永不越沿」由 `stays_above (r : ℚ → ℚ) : ¬ Cross (market 6 r)`（`B17Models.lean:123-128`）支持（在 `exhaustion_necessary` 中实例化为 `¬ Cross noBudget`；另 `all_high_suffixes_miss` 证任意长度后缀上 `DivCrossedCore = false`）。
3. `noPull`（删一致正回复，留其余五项）逐项定理支持（汇总于 `pullback_necessary`，`B17Models.lean:149-156`）：
   - `Live noPull`：`market_live 6 wrong (by decide)`
   - `Inertia noPull`：`market_inertia 6 wrong (by decide) (by decide)`
   - `Exhaust noPull`：`matched_budget 6 wrong (by decide +kernel) (by decide +kernel)`（首步残余 1，后续恒 0，满足预算 1）
   - `Now noPull signal`：`(signal_and_registration 6 wrong).1`
   - `Registered noPull`：`(signal_and_registration 6 wrong).2`
   - `¬ Pull noPull`：由 `pullback_necessary` 内部用 `wrong 6 = 2` 推出 `¬ wrong 6 ≤ -1`。
   - 「永不越沿」由 `stays_above wrong` 支持（实例化为 `¬ Cross noPull`）。
   - 细微注记：受审代码对 `noBudget` 证了全称预算否定 `no_finite_budget`，对 `noPull` 仅证了固定强度 `1` 的 `¬ Pull noPull`，未单列 `∀ c : ℚ, ¬ PullbackHyp noPull.anchor noPull.restore c`。因 `wrong 6 = 2 > 0`，全称强度否定实际成立，审计侧已在 `r5_models_nondegenerate` 中补证。

### R6 落核不成立

结论：支持

证据：
1. 反模型 `jumping = market 1 inward` 上六项前件全真而后续样本永不落核，汇总于 `full_jump`（`B17Models.lean:158-173`），六项逐项定理支持：
   - `Live jumping`：`market_live 1 inward (by decide)`
   - `Inertia jumping`：`market_inertia 1 inward (by decide) (by decide)`
   - `Exhaust jumping`：`matched_budget 1 inward (by decide +kernel) (by decide +kernel)`
   - `Pull jumping`：`inward_pull 1`
   - `Now jumping signal`：`(signal_and_registration 1 inward).1`
   - `Registered jumping`：`(signal_and_registration 1 inward).2`
   同时 `full_jump` 第 7、8 分量证了 `Cross jumping`（`t = 9` 时 `price 1 9 = 1 ≤ 5`）与 `¬ Touch jumping`（对所有 `t > 8`，`price 1 t ∈ {1, 7}` 均不在 `[3, 5]` 内）。`touch_variants_fail`（`B17Suffix.lean:17-28`）据此否证了六项全留、四项逐删与四项同删推出 `Touch` 的全部六种变体。
2. 项目在线盘背判据确实为真：
   - `event_online`（`B17Market.lean:130`）证 `ConsolDivEntry rule analyse 0 3 obs .up spec .strict = true`。
   - `signal_and_registration`（`B17Models.lean:22-31`）证 `DivOnline rule analyse 0 3 (H (market low r)) .up spec .strict = true`。
   - `event_data`（`B17Suffix.lean:13`）固定前段力度 `evalForce spec obs .up .earlier = some 6`、后段力度 `evalForce spec obs .up .later = some 5`（严格下降）。
3. 最近枢配准确实是 `[3, 5]`：
   - `event_recent`（`B17Market.lean:131`）固定 `(stage []).recent 0 (stage []).steps.length = some newZ ∧ newZ.core = anchor`。
   - `signal_and_registration` 第 2 分量固定 `Registered (market low r)`。
   - `event_data`（`B17Suffix.lean:12`）固定 `newZ.core.lo = 3 ∧ newZ.core.hi = 5`（`7→2`、`2→5`、`5→3` 三段公共交 `[3, 5]`）。
4. `DivCrossedCore` 与 `DivTouchedCore` 取值固定定理：
   - 首根后续样本 `[1]`（`event_data` 固定 `future 1 1 = [1]`）：`bool_jump`（`B17Models.lean:175-177`）固定 `DivCrossedCore rule analyse 0 3 obs [1] .up spec .strict = true ∧ DivTouchedCore rule analyse 0 3 obs [1] .up spec .strict = false`。
   - 任意长度后续前缀 `future 1 n`：`all_jump_suffixes_miss (n : ℕ)`（`B17Suffix.lean:30-43`）固定 `DivTouchedCore rule analyse 0 3 obs (future 1 n) .up spec .strict = false`。
   - 高位反模型任意长度前缀 `future 6 n`：`all_high_suffixes_miss (n : ℕ)`（`B17Suffix.lean:45-58`）固定 `DivCrossedCore rule analyse 0 3 obs (future 6 n) .up spec .strict = false`。
5. 与主干台账一致性：固定提交 `formal_math/HISTORY.md:21` 明写 B-17「收窄动力学保证为 `Chan.Hypotheses.DivReturnsToCenterStmt`（`Chan/Hypotheses/Dynamics.lean:101-114`），仅要求后续存在时刻越过或触及离开侧核沿（与 `Chan/Defs/Dynamics/Divergence.lean` 的 `DivCrossedCore`、`DivTouchedCore` 显式区分越沿与离散落核）」，`Dynamics.lean:38,99` 与 `Divergence.lean:327-329` 亦明示允许跳穿整个核。本结果与主干台账表述完全一致，并经内核证明确认了现行六项前件确无法保证离散样本落核。

### R7 纸证与原文

结论：支持

证据：
1. 纸面论证原件出处与逐步对应：
   - 经实读 `/Volumes/AgentStorage/fm/tmp/fable-rulings/2322-RULINGS.md` 第 284 至 292 行（第 7.2 节「论证」第 (1) 项），出处完全属实。该节确已给出「选项 B（一致正回复）加推力预算推出有限步越沿并附显式期限 `M`」的纸面论证，并在第 292 行明确写明「这个证明只用了回复假设与衰竭假设，没有用到惯性假设、活性假设与柱组假设」。
   - 逐步对应核查：`REPORT.md:57-63` 的第 1 至 4 步与 `2322-RULINGS.md:288-291` 逐公式对应（定义 `a = s + 1`、`v_a = x(a) - x(a-1)`，由回复力上界 `-γ` 与残余正部预算 `B` 得 `v(a+j) ≤ v_a + B - γj`，再累加得 `x(a+m) ≤ x(a) + m(v_a + B) - γm(m+1)/2`，放宽至 `max(v_a, 0) + B` 后取最小正整数 `M`）；第 5 步诚实说明 Lean 证明 `scalar_cross` 改用两次阿基米德比较消去二次式，且未把显式期限 `M` 列作本次 Lean 定理。
   - 报告第 55 行所指四份辅助材料经实读核验全部行号属实：`2296-pr1/REPORT.md:44`、`fm-pre-block-extreme/REPORT.md:873-888`（抄录命题原文）、`2296-ledger-gate-prep/PREP-AUDIT.md:67`、`2296-decl-diff-d4/inputs/r2.md:177`（指向 #2322 第 7.2 节；顺记该旧件当时漏列了最近枢配准，仅记为三项未用前件，后由 `PREP-AUDIT.md:67` 与 `2296-pr1/REPORT.md:44` 补齐为四项）。
2. 博文引文四步核对（正本路径固定为 `Newchanlun/NewChanlun@d30836a667445adfa75ea4193db4a38af032f03f:docs/chanlun/text/blog/`）：
   - 核验覆盖 `REPORT.md:222-235` 全部 11 处逐字摘引：`029:16`、`029:30`、`029:38`、`029:52`、`098:16`、`024:46`、`024:44`、`017:60`、`033:34`、`033:26`（两处）。
   - 四步结果全部通过：(1) 行号全部准确，五课作者署名均在第 12 行，正文界线行号 `029:90`、`098:48`、`033:52`、`024:52`、`017:98` 全部准确；(2) 11 处摘引与固定提交正本逐字符完全一致（含 `024:46` 中的不间断空格 `B\xa0段`）；(3) 所有引文均在各自 `---------↑正文---------` 界线之前，且无行首「（注：」「(娇注：」类编者注标记；(4) 经核对整行全文，均无行内夹注。
3. `.chanlun/definitions/beichi.md` 转述核实：
   - 逐段核对固定提交 `.chanlun/definitions/beichi.md`：第 41 行确引用 `chan99 0016:21【编纂版·正文】`（文字多「走势」二字，报告改以博文 `098:16` 独立核对）；第 89 至 93 行确录 029:16 三种转折分类；第 99 至 104 行与第 623 至 631 行确以对称回拉解释弱的一侧必被拉回；第 652 至 657 行确将趋势背驰写作「回跌/回升**至少**回到B段中枢内」并标严格保证、将盘整背驰写作「回拉到原来的中枢内」且可能形成第三类买卖点；第 669 行确标「结论（生成态，待进一步验证）」、第 674 行提及回拉；第 855 至 858 行确为离开段结算区分 `[ZD, ZG]` 与 `[DD, GG]` 而未改 029:30 的 DD。转述全部属实。

### R8 这个结果意味着什么（只陈述，不裁）

结论：支持但须加限定

说明：报告对主干引用检索与原文依据的事实陈述基本准确，但本节须补齐若改为两项前件定理时涉及受锁模块、目录分层与台账同步的具体联动清单，并明确点明两项必需前件作为强未来路径建模假设的实质边界（以下仅陈述事实，不作裁定）。

1. 主干固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 全仓检索结果（见 `logs/REFS.log`）：
   - Lean 声明引用：全仓仅 `formal_math/Chan/Hypotheses/Dynamics.lean:101-114` 自身定义了 `def DivReturnsToCenterStmt`。整个固定提交的 Lean 代码中，没有任何其他声明引用、调用或以假设形式传入 `DivReturnsToCenterStmt`；`Chan.Hypotheses.Dynamics` 模块本身在固定提交中亦无任何 Lean 导入方。
   - 非证明性台账与声明锁（共 3 处）：
     - `formal_math/HISTORY.md:21`（B-17 条目及未证前件收束占位备注）。
     - `formal_math/formalization.yaml:1136-1193`（B-17 条目；第 1193 行 `history_revision` 与 `HISTORY.md:21` 精确对应，当前 `disposition: "定义"`、`delivery_state: "已转主线定义"`）。
     - `formal_math/statement-lock.json:3294`（锁定 `"Chan.Hypotheses.DivReturnsToCenterStmt"` 哈希；因 `formal_math/verification/auditor/Auditor/EnvGates.lean:32-33` 将 `Chan.Hypotheses` 纳入受锁前缀 `lockedMod`）。
2. 若将 `DivReturnsToCenterStmt` 改为两项前件的定理，各引用与关联处需要的变化：
   - 现有 Lean 下游调用方改动量为零（固定提交中无调用方）。
   - `formal_math/Chan/Hypotheses/Dynamics.lean:101-114`：作为受锁模块声明，必须另开 `decl` 票走声明变更流程。若将原 6 前件命题改写为仅含 `ExhaustionHyp` 与 `PullbackHyp` 的定理，则 `divNow` 参数及 `prefixOf`/`readStage`/`depth`/`livenessBound`/`accelerationCap`/`rule` 均不再参与该定理类型（需决定是继续接收 `DynamicsInputs` 仅读其子集字段，还是平铺参数或单建轻量输入结构）。
   - 模块分层与导入影响：若将证明体直接放入 `Chan/Hypotheses/Dynamics.lean`，需为该受锁模块新增 Mathlib 阿基米德性质与算术策略依赖（注：`Headers.lean:52` 仅禁止受锁模块导入包内未锁定模块，不禁止标准 Mathlib，但仍会扩大 `Dynamics.lean` 依赖面）；若保持 `Chan/Hypotheses/` 仅放假设命题、`Chan/Proofs/` 放证明（比照 `Chan/Proofs/Fm10bExpandBranch.lean`），则需决定是修改 `DivReturnsToCenterStmt` 为两前件命题并在 `Chan/Proofs/` 落地定理，还是同时保留原业务身份外壳。
   - `formal_math/statement-lock.json:3294`：须随受锁声明改动同步重算哈希（若移出受锁模块或更名，则相应删改锁定键）。
   - `formal_math/HISTORY.md:21` 与 `formal_math/formalization.yaml:1136-1193`：须移除旧占位备注「纸面论证未用到这四项前件，不表示这四项前件已被证明多余，命题原形保持不变；后续票占位 FM-动力学前件收束（#待开）」，同步更新 B-17 的命题口径、定理状态与 `history_revision` 精确一致记录。
3. 两项前件本身（推力衰竭、一致正回复）在原文中的依据与建模边界：
   - 推力衰竭 `ExhaustionHyp`（`Dynamics.lean:32-35, 84-86`）：原文有定性依据，即 `033:26`【正文】「对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了」与 `033:34`【正文】「c的力度不够，那就自然要回到B里」。但将其写为「把价格二阶差分减回复力定义为残余推力，且对自 `onset` 起的整个无限未来前缀正部总和施加同一全局常数上界 `B`」，原文无字面依据，纯属离散力学建模假设。它把原本「当下可观测的前后段相对力度比较」替换成了跨全部未来时刻的全局总冲量上界。
   - 一致正回复 `PullbackHyp`（`Dynamics.lean:40-42`）：原文有定性物理隐喻依据，即 `033:26`【正文】「而中枢有这样的特性，就是对无论向上或向下离开的，都有相同的回拉作用」与 `033:24`【正文】的多中枢星球引力合力比喻。但将其写为「对全部核外有理价位（无作用半径限制、无上界、忽略远方新中枢及其他级别合力）均存在同一严格正常数下界 `strength > 0`」，原文无字面依据，纯属为使离散力学越沿论证闭合而引入的强建模假设（正如 `#2322` 第 7.3 节所指，该假设本身即与有界作用范围互斥，且允许一步跳穿闭核）。

## 三、清单之外的发现

1. **命题退化为纯有理数二阶差分引理的深层原因**：`drop_four` 不使用背驰判据 `divNow`、最近枢配准、活性与惯性，根源在于主干将 `residual` 定义为二阶差分减回复力的恒等式，并由 `ExhaustionHyp` 与 `PullbackHyp` 直接把「未来总外推力有限」与「核外处处存在一致正回拉」作为先验假设写入前提。换言之，缠论动力学中最困难的桥梁问题（「为什么当下背驰之后，未来不会再有新买盘推力破坏背驰，也不会在远处生成新中枢改变引力场」）已经被整体前置假定在这两项前提之中，剩余可证部分仅为与缠论结构完全无关的标量序列算术引理 `scalar_cross`。
2. **受审代码唯一正见证 `jumping` 未实质触发多步减速机制**：在受审代码里，同时满足 `Exhaust` 与 `Pull` 的具体模型只有 `jumping`，其时刻 8 价为 8、时刻 9 价为 1（`≤ 5`），在 `n = 1` 步即直接满足 `Cross`，并未实际走过多步核外减速再折返的过程。审计侧通过 `AuditChecks.lean` 补充构造并经内核验证了 `paraModel`（核外停留 9 步、至 `t = 10` 才越沿），补齐了该处非平凡性核验。
3. **两处细微的定理覆盖遗漏与不对称**：
   - 受审代码为 `noBudget` 证了全称预算否定 `no_finite_budget (B : ℚ)`，但为 `noPull` 仅证了固定强度 `1` 的 `¬ Pull noPull`，未单列 `∀ c : ℚ, ¬ PullbackHyp noPull.anchor noPull.restore c`。
   - 受审代码未将「起初价格确在核外」（`anchor.hi < price onset`，即 `5 < 8`）单列为内核定理。
   上述两项在数学上均成立，审计侧已在 `AuditChecks.lean` 的 `r3_jumping_nontrivial` 与 `r5_models_nondegenerate` 中补证。
4. **旧教义 `beichi.md:656-657` 与博文 `024:44` 存在局部口径张力**：报告第 228 行正确指出 `024:44` 的盘整背驰实例是「其后的次级别回跌并不重新回到前面的中枢里，就在 18 日 9 点 45 分构成了标准的第三类买点」，第 239 行又如实转述 `.chanlun/definitions/beichi.md:656-657` 对盘整背驰写「回拉到原来的中枢内 / 但不一定大幅反转，可能形成第三类买卖点」。两相对照可见 `beichi.md:656-657` 自身将「回拉中枢内」与「形成第三类买卖点」并置，与 `024:44` 原文存在张力（属既有教义文本遗留，非本受审报告引入的错误）。

## 四、产物与日志位置、镜像提交 SHA

审计目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/`

| 产物或日志 | 路径 | 说明 |
|:---|:---|:---|
| 本审计报告 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/AUDIT.md` | 完整独立审计报告 |
| 受审源码独立拷贝 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/ChanExplore/` | 与受审目录逐字节一致的 4 个 Lean 源文件 |
| 独立内核核验脚本 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/AuditChecks.lean` | 核验 R2 定义等式、R3 见证（含多步 `paraModel`）与 R5 全称强度否定 |
| 重编日志 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/logs/BUILD.log` | Lean 4.36.0 清产物零警告重编记录 |
| 27 条定理公理日志 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/logs/AXIOMS.log` | 全部 27 条受审定理公理检查 |
| 审计核验公理日志 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/logs/AUDIT_CHECKS.log` | 7 条审计辅助定理的编译与公理检查 |
| 卫生与源码比对日志 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/logs/HYGIENE.log` | 危险词零命中、定理计数与源码一致性核对 |
| 锁定文件逐字节比对日志 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/logs/LOCKED_DIFF.log` | 28 个主干 `Chan/Defs` 与 `Chan/Hypotheses` 文件 Git blob SHA 核对 |
| 主干引用检索日志 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/logs/REFS.log` | 固定提交全仓 `DivReturnsToCenterStmt` 引用检索结果 |
| 参考快照目录 | `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/ref/` | 固定提交源码、台账、教义、五课博文正本与票 #2478 文本 |

镜像分支：`wip/fm-pre-research-mirror`，目录：`pre-research/fm-pre-2478-audit/`。
镜像提交 SHA 可通过 `git log -1 --format=%H --fixed-strings --grep='mirror(pre-research): 2478-audit'` 在镜像分支查得；本次同步回执与提交 SHA 见本地 `logs/MIRROR.log` 与下方回填行。

本次镜像提交 SHA：`7a1558583656afc80197af014c1f90685ff6a945`（分支 `wip/fm-pre-research-mirror`，回执见 `logs/MIRROR.log`）。
