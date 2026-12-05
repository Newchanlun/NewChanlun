# 票 #2478 非作者独立审计报告

受审对象：`/Volumes/AgentStorage/fm/tmp/fm-pre-2478-dyn/`（入口 `REPORT.md`，作者 gpt-6.2-astra）
审计工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/`
基线固定提交：`Newchanlun/NewChanlun@d30836a667445adfa75ea4193db4a38af032f03f`

## 一、总评

待全部八项（R1 至 R8）核验完成后填写。

## 二、R1 至 R8 逐项审计

### R1 重编与卫生

结论：支持

证据：
1. 环境与磁盘预检：开工前核查 `df -h / /Volumes/AgentStorage`，内置盘可用 9.8 GiB（大于 1.5 GiB），外置盘 `/Volumes/AgentStorage` 可用 89 GiB（大于 6 GiB）。原有中断残留目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2478-audit/` 已整体清除，重新建立后仅复制受审目录的 4 个 Lean 源文件（`ChanExplore/B17Cross.lean`、`B17Market.lean`、`B17Models.lean`、`B17Suffix.lean`）与验证脚本（`AuditAxioms.lean`、`run-lean.sh`、`verify.sh`），未复制任何 `.olean` 或 `.lake` 构建产物；与受审目录 `ChanExplore/` 做 `diff -ru` 确认源码逐字节一致。
2. 清产物重编通过：在独立审计目录运行 `bash verify.sh`（沿用 `run-lean.sh` 指定的 Lean 4.36.0 与基座 `/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4`，编译选项 `-j1 -DwarningAsError=true -DautoImplicit=false`），全部 4 个模块无警告、无错误编译通过，详见 `logs/BUILD.log`。
3. 卫生检索零命中：在 `ChanExplore/` 下对 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`opaque`、`ofReduceBool` 做整词正则检索，全部零命中。
4. 公理清单核对：4 个模块共声明 27 条 `theorem`（0 条 `lemma`），与 `AuditAxioms.lean` 逐条一致。经独立重跑 `AuditAxioms.lean`，27 条定理的依赖公理全部仅为 `[propext, Classical.choice, Quot.sound]`，未引入任何自定义公理、编译器信任公理或 `Lean.ofReduceBool`，详见 `logs/AXIOMS.log`。
5. 底层定义逐字节对齐主干固定提交：通过 `gh api` 拉取 `Newchanlun/NewChanlun@d30836a667445adfa75ea4193db4a38af032f03f` 的树对象，将基座 `/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4` 中 `Chan/Defs/`（27 个文件）与 `Chan/Hypotheses/`（1 个文件，共 28 个文件）的 Git blob SHA 与固定提交逐文件比对，28/28 全部匹配，0 差异。

### R2 命题没有被换掉

结论：支持

证据：
1. 缩写逐项与主干 `Chan/Hypotheses/Dynamics.lean:101-114` 定义等价（注：`ℚ` 与 `Rat` 在 Mathlib/Lean 中为同一类型记号）：
   - `Test`（`B17Cross.lean:9`）展开为 `Chan.Defs.Path.History ℚ → Decomposition ℚ → Dir → Prop`，与 `DivReturnsToCenterStmt` 第二参数 `divNow` 类型相同。
   - `H s`（`:10`）展开为 `prefixOf s.price (s.onset + 1)`，与 `Dynamics.lean:103` 的 `let h` 相同。
   - `D s`（`:11`）展开为 `(s.readStage s.depth (H s)).val`，与 `Dynamics.lean:104` 的 `let d` 相同。
   - `Live s`（`:12`）展开为 `LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price`，与 `:105` 相同。
   - `Inertia s`（`:13`）展开为 `InertiaHyp s.price s.accelerationCap`，与 `:106` 相同。
   - `Exhaust s`（`:14`）展开为 `ExhaustionHyp s.residual s.side s.onset s.thrustBudget`，与 `:107` 相同。
   - `Pull s`（`:15`）展开为 `PullbackHyp s.anchor s.restore s.minRestoringForce`，与 `:108` 相同。
   - `Now s q`（`:16`）展开为 `q (H s) (D s) s.side`，与 `:109` 相同。
   - `Registered s`（`:17`）展开为 `∃ z, (D s).recent 0 (D s).steps.length = some z ∧ z.core = s.anchor`，与 `:110` 相同。
   - `Cross s`（`:18-19`）展开为 `∃ t, s.onset < t ∧ match s.side with | .up => s.price t ≤ s.anchor.hi | .down => s.anchor.lo ≤ s.price t`，与 `:111-114` 相同。
   - `Touch s`（`:20`）为作者新增对比命题 `∃ t, s.onset < t ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi`，用于检验更强的「后续样本落入闭核」，未替代主干结论。
2. 内核定义等式核验：审计脚本 `AuditChecks.lean` 通过 `rfl` 证明了 `r2_stmt_defeq`（`(Live s → Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s) = DivReturnsToCenterStmt s q`）以及 `r2_pinned_body_defeq`（确认已编译 `.olean` 中的 `DivReturnsToCenterStmt` 与固定提交 `Dynamics.lean:101-114` 字面展开定义相同）。
3. `theorem original` 类型核验：`B17Cross.lean:100` 声明 `theorem original (s : DynamicsInputs) (q : Test) : DivReturnsToCenterStmt s q`，审计定理 `r2_original_type` 直接将其赋给主干原类型 `∀ (s : DynamicsInputs) (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop), DivReturnsToCenterStmt s q`，无加强前件或削弱结论。

### R3 不是空真

结论：支持

证据：
1. 同时满足 `Exhaust` 与 `Pull` 且起初在核外的具体模型（内核定理固定）：
   - 受审模型 `jumping`（`market 1 inward`）：审计定理 `ChanAudit.B17.r3_jumping_nontrivial` 在内核中固定 `Exhaust jumping ∧ Pull jumping ∧ jumping.anchor.lo < jumping.anchor.hi ∧ jumping.anchor.hi < jumping.price jumping.onset`（其中 `anchor = [3, 5]`，`onset = 8`，`price 1 8 = 8 > 5`）。受审代码本身虽在 `full_jump` 中证了 `Exhaust jumping` 与 `Pull jumping`，但未单列 `jumping.anchor.hi < jumping.price jumping.onset` 定理；审计侧已补证。另外需注意 `jumping` 在 `t = 9` 时即有 `price 1 9 = 1 ≤ 5`，一步越沿，未经历多步核外减速。
   - 审计人另构多步核外减速模型 `paraModel`（`AuditChecks.lean`）：`paraPrice t = (12 + 9t - t^2)/2`，`anchor = [3, 5]`，`onset = 0`，`thrustBudget = 0`，`minRestoringForce = 1`。审计定理 `ChanAudit.B17.r3_para_nontrivial` 固定 `Exhaust paraModel ∧ Pull paraModel`，且价格在 `t = 0..9` 全部严格高于上沿 5（依次为 `6, 10, 13, 15, 16, 16, 15, 13, 10, 6`），经历正初速度继续远离与多步减速后，直到 `t = 10`（`price = 1 ≤ 5`）才越沿。这彻底排除两项前件矛盾或仅能在首步平凡成立的可能。
2. `Cross` 不恒真的见证：受审定理 `stays_above` 对任意回复场给出 `¬ Cross (market 6 r)`；具体化为 `exhaustion_necessary` 中的 `¬ Cross noBudget` 与 `pullback_necessary` 中的 `¬ Cross noPull`（审计汇总为 `r3_cross_not_tautology`）。在 `market 6 r` 上，对所有 `t > 8`，`price 6 t ∈ {6, 7}` 恒大于 `5`。
3. 时刻严格晚于背驰起点：`Cross s` 与主干 `Dynamics.lean:111` 均为 `∃ t, s.onset < t ∧ ...`，`scalar_cross` 结论为 `∃ n : ℕ, 0 < n ∧ x n ≤ edge`，`drop_four` 取 `t = s.onset + n`，由 `0 < n` 严格保证 `s.onset < t`（即 `t ≥ s.onset + 1`），不允许取起点时刻 `s.onset`。
4. `scalar_cross` 前提 `step` 的推导与主干定义细节审视：
   - 推导路径（上行例，下行对称）：主干 `Dynamics.lean:84-86` 将残余推力定义为 `s.residual t = (s.price (t+2) - s.price (t+1)) - (s.price (t+1) - s.price t) - s.restore (s.price (t+1))`。这是一个定义恒等式，等价于二阶差分等于 `s.residual t + s.restore (s.price (t+1))`。在 `edge < x (i+1)`（即 `s.anchor.hi < s.price (s.onset + i + 1)`）时，`Pull` 给出 `s.restore (s.price (s.onset + i + 1)) ≤ -c`（`c = s.minRestoringForce > 0`），结合 `f i ≤ max 0 (f i)` 立即得到 `step`：`(x (i+2) - x (i+1)) - (x (i+1) - x i) ≤ max 0 (f i) - c`。随后 `Exhaust` 的第 2 分量直接作为 `budget` 喂入 `scalar_cross`（甚至未用到 `Exhaust` 第 1 分量 `0 ≤ budget`，因为 `budget 0` 已蕴含 `0 ≤ B`）。
   - 主干定义细节是否让命题变弱：未出现令命题退化为空真的漏洞，但存在三处决定性的建模强弱特征必须点明：其一，`residual` 由价格轨迹与回复力倒算定义，运动方程是定义恒等式；一旦 `Exhaust` 对整个无限未来的倒算残余正部之和加了全局有限上界 `B`，且 `Pull` 在全部核外施加一致正下界 `c > 0`，二阶差分均值在核外必然趋于负值，因此「仅凭这两项就能迫使路径越沿」是这两项前件极强带来的必然算术后果，而非空真。其二，结论核沿取闭（`≤ anchor.hi` / `≥ anchor.lo`）与 `Pull` 作用在严格核外（`anchor.hi < p` / `p < anchor.lo`）是精确互补；若 `Pull` 不覆盖边界而结论改为严格不等式，常值停在核沿的路径就会构成反例。其三，原命题确实未要求 `s.price s.onset` 或 `s.price (s.onset + 1)` 在核外（若 `s.price (s.onset + 1)` 已在核内或越沿侧，则 `t = s.onset + 1` 直接满足结论），但这不削弱 `s.price (s.onset + 1)` 确在核外时的非平凡证明（如 `paraModel` 所示）。

### R4 四项可删

结论：支持

证据：
1. 五条定理陈述与报告表格（`REPORT.md:7-13`）逐项核对一致：
   - `drop_live`（`B17Cross.lean:84-86`）：`Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s`，对应表格删去活性 `LivenessHyp`。
   - `drop_inertia`（`B17Cross.lean:88-90`）：`Live s → Exhaust s → Pull s → Now s q → Registered s → Cross s`，对应表格删去惯性 `InertiaHyp`。
   - `drop_now`（`B17Cross.lean:92-94`）：`Live s → Inertia s → Exhaust s → Pull s → Registered s → Cross s`，对应表格删去当下背驰 `divNow h d s.side`（删去后不再需要谓词参数 `q`）。
   - `drop_registration`（`B17Cross.lean:96-98`）：`Live s → Inertia s → Exhaust s → Pull s → Now s q → Cross s`，对应表格删去最近枢配准。
   - `drop_four`（`B17Cross.lean:55`）：`Exhaust s → Pull s → Cross s`，对应表格四项同时去掉。
   前四条及 `original` 均直接委托 `drop_four`，丢弃未使用前件后推出 `Cross s`。
2. 「可删」的准确含义与报告分寸：
   - 这里的「可删」严格指逻辑蕴含意义上的前件冗余：对于目标结论 `Cross s`，删去上述任一项或四项同时删去，余下前件（核心为 `Exhaust s` 与 `Pull s`）仍可在内核中推出同一结论 `Cross s`。
   - 报告未说过头：`REPORT.md:15` 显式限定「这里的『可删』说的是动力学定理的逻辑前件。若要把结论读成『这一次已识别的背驰，回到它自己的最后一个中枢』，还得说明确有背驰、锚定的是哪个枢。建议把两项前件的越沿定理作为数学依据，保留业务入口表达事件与目标的身份。本票没有改受锁声明」；`REPORT.md:218` 亦明确说明 `drop_four` 不推出业务布尔查询 `confirmedBy` 为真。

### R5 两项必需

结论：支持

证据：
1. 反模型非退化核查：
   - 两个反模型 `noBudget = market 6 inward` 与 `noPull = market 6 wrong` 共用前缀 `obs = [5,2,4,1,7,2,5,3,8]`（长度 9，非空；底层 `price low : InfPath Rat` 为无限序列），锚定核区间 `anchor = [3, 5]`（宽度 2，非退化；由 `event_data` 给出 `newZ.core.lo = 3 ∧ newZ.core.hi = 5`，并由审计定理 `ChanAudit.B17.r5_models_nondegenerate` 在内核固定 `anchor.lo < anchor.hi`）。
   - 起初价格确在核外：`onset = 8`，`price 6 8 = 8 > 5 = anchor.hi`（受审代码未单列此不等式定理，审计定理 `r5_models_nondegenerate` 已补证 `noBudget.anchor.hi < noBudget.price noBudget.onset` 与 `noPull.anchor.hi < noPull.price noPull.onset`）。
   - 构造结构非空：`stage []` 含 7 个已完成段、1 个已完成块 `firstBlock []`、2 个不同中枢 `[oldZ, newZ]`（`event_data`）；`signal` 调用主干真实在线背驰判定 `DivOnline`（且 `ConsolDivEntry` 严格模式为真，`event_online`），非恒真占位符。
   - 需加一条结构说明：`reader` 在 `t > 8` 后直接将相邻原始价格段追加到 `stage` 的 `steps` 尾端而不继续做动态切块，`analyse` 仅在 `(0, obs)` 返回 `some eventFrame`。该构造完全满足主干 `Decomposition`、`StageReader`、`LivenessHyp` 与 `DivOnline` 的全部字面要求，不存在违规。
2. `noBudget`（删去推力衰竭，保留其余五项）逐项定理支持（汇总于 `exhaustion_necessary`，`B17Models.lean:141-147`）：
   - `Live noBudget`：`market_live 6 inward (by decide)`
   - `Inertia noBudget`：`market_inertia 6 inward (by decide) (by decide)`
   - `Pull noBudget`：`inward_pull 6`
   - `Now noBudget signal`：`(signal_and_registration 6 inward).1`
   - `Registered noBudget`：`(signal_and_registration 6 inward).2`
   - `¬ Exhaust noBudget`：`no_finite_budget 1`
   - 「任何有限预算都不够」：由 `no_finite_budget (B : ℚ) : ¬ ExhaustionHyp noBudget.residual .up 8 B`（`B17Models.lean:130-139`）支持（自时刻 8 起残余依次为 `15, 14, 10, 14, 10, ...`，每项均不少于 1，前缀和无界）。
   - 「永不越沿」：由 `stays_above (r : ℚ → ℚ) : ¬ Cross (market 6 r)`（`B17Models.lean:123-128`）支持（在 `exhaustion_necessary` 末项实例化为 `¬ Cross noBudget`；另 `all_high_suffixes_miss` 证了任意长度后续前缀上的布尔查询 `DivCrossedCore = false`）。
3. `noPull`（删去一致正回复，保留其余五项）逐项定理支持（汇总于 `pullback_necessary`，`B17Models.lean:149-156`）：
   - `Live noPull`：`market_live 6 wrong (by decide)`
   - `Inertia noPull`：`market_inertia 6 wrong (by decide) (by decide)`
   - `Exhaust noPull`：`matched_budget 6 wrong (by decide +kernel) (by decide +kernel)`（首步残余 1，此后恒 0，满足预算 1）
   - `Now noPull signal`：`(signal_and_registration 6 wrong).1`
   - `Registered noPull`：`(signal_and_registration 6 wrong).2`
   - `¬ Pull noPull`：`pullback_necessary` 证明体内由 `wrong 6 = 2` 反证 `¬ wrong 6 ≤ -1`。
   - 「永不越沿」：由 `stays_above wrong` 支持（实例化为 `¬ Cross noPull`）。
   - 审计细微注记：受审代码对 `noBudget` 证了对任意有限预算 `B` 均不成立（`no_finite_budget`），但对 `noPull` 仅证了针对参数 `minRestoringForce = 1` 的 `¬ Pull noPull`，未单列 `∀ c : ℚ, ¬ PullbackHyp noPull.anchor noPull.restore c`。因 `wrong 6 = 2 > 0`，该全称否定实际成立，审计侧已在 `r5_models_nondegenerate` 中补证。

### R6 落核不成立

结论：支持

证据：
1. 模型 `jumping = market 1 inward` 上六项前件全真而后续样本永不落核，汇总于 `full_jump`（`B17Models.lean:158-173`），六项逐项定理支持：
   - `Live jumping`：`market_live 1 inward (by decide)`
   - `Inertia jumping`：`market_inertia 1 inward (by decide) (by decide)`
   - `Exhaust jumping`：`matched_budget 1 inward (by decide +kernel) (by decide +kernel)`
   - `Pull jumping`：`inward_pull 1`
   - `Now jumping signal`：`(signal_and_registration 1 inward).1`
   - `Registered jumping`：`(signal_and_registration 1 inward).2`
   同定理第 7、8 分量证了 `Cross jumping`（`t = 9` 时 `price 1 9 = 1 ≤ 5`）与 `¬ Touch jumping`（对所有 `t > 8`，`price 1 t ∈ {1, 7}`，均不在 `[3, 5]` 内）。`touch_variants_fail`（`B17Suffix.lean:17-28`）据此否定了六项全留、四项逐删与四项同删推出 `Touch` 的全部六种变体。
2. 项目在线盘背判据确实为真：
   - `event_online`（`B17Market.lean:130`）经 `decide +kernel` 证明 `ConsolDivEntry rule analyse 0 3 obs .up spec .strict = true`。
   - `signal_and_registration`（`B17Models.lean:22-31`）证明 `DivOnline rule analyse 0 3 (H (market low r)) .up spec .strict = true`。
   - `event_data`（`B17Suffix.lean:13`）固定前段力度 `evalForce spec obs .up .earlier = some 6`、后段力度 `evalForce spec obs .up .later = some 5`（严格变弱，符合 `.strict` 模式）。
3. 最近枢配准确实是所称区间 `[3, 5]`：
   - `event_recent`（`B17Market.lean:131`）固定 `(stage []).recent 0 (stage []).steps.length = some newZ ∧ newZ.core = anchor`。
   - `signal_and_registration` 第 2 分量固定 `Registered (market low r)`。
   - `event_data`（`B17Suffix.lean:12`）固定 `newZ.core.lo = 3 ∧ newZ.core.hi = 5`（对应 `7→2`、`2→5`、`5→3` 三段公共交 `[3, 5]`）。
4. `DivCrossedCore` 与 `DivTouchedCore` 的取值定理：
   - 首根后续样本 `[1]`（`event_data` 固定 `future 1 1 = [1]`）：由 `bool_jump`（`B17Models.lean:175-177`）固定 `DivCrossedCore rule analyse 0 3 obs [1] .up spec .strict = true ∧ DivTouchedCore rule analyse 0 3 obs [1] .up spec .strict = false`。
   - 任意长度后续前缀 `future 1 n`：由 `all_jump_suffixes_miss (n : ℕ)`（`B17Suffix.lean:30-43`）固定 `DivTouchedCore rule analyse 0 3 obs (future 1 n) .up spec .strict = false`。
   - 对照高位路径任意长度后缀 `future 6 n`：由 `all_high_suffixes_miss (n : ℕ)`（`B17Suffix.lean:45-58`）固定 `DivCrossedCore rule analyse 0 3 obs (future 6 n) .up spec .strict = false`。
5. 与主干台账一致性核对：固定提交 `formal_math/HISTORY.md:21` 对 B-17 写明「收窄动力学保证为 `Chan.Hypotheses.DivReturnsToCenterStmt`（`Chan/Hypotheses/Dynamics.lean:101-114`），仅要求后续存在时刻越过或触及离开侧核沿（与 `Chan/Defs/Dynamics/Divergence.lean` 的 `DivCrossedCore`、`DivTouchedCore` 显式区分越沿与离散落核）」，`Dynamics.lean:38,99` 与 `Divergence.lean:327-329` 亦明示允许跳穿整个核。上述反模型结果与主干台账口径完全一致，并用机器证明印证了台账当时不做「落核」承诺的必要性。

