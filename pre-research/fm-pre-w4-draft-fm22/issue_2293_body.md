## Destination

**彻底从零开始（Clean-Slate First Principles）**，效仿 2026 年 Anthropic（FLT）与 OpenAI（`openai/math` + Correction Week 教训）及 Lean FRO（`lake check --paranoid` + `lake comparator` + Verso Blueprint）的 AI-for-Math 工程范式，在独立纯数学包 `formal_math/`（Lean `v4.36.0` + Mathlib4 `v4.36.0`）中完成**原典全量考据 + 严格数学修复的新缠论公理体系**：

- **抽象核为主体**：「抽象折线 → 中枢 → 级别规则接口 → 级别塔」为核心，K 线/分型/笔/线段降为可替换基底实例；
- **原典漏洞先证伪再修复**（决策 0 = 乙）：全量扫完 108 课正文与全部答疑，原典漏洞/矛盾在 `Chan/Audit/` 留反例对照，公理自洽的严格修复版落 `Chan/Defs/` 主线；
- **追求动力学本质（MACD 仅作代理）**：在 M16 用无近似核恒等式拆清代理本质并收敛结构内蕴力度定义，在 M19a + M19b（`ChanDyn`）尽可能向深处探索动力学公理化可证边界；
- **全包硬质量**：零 `sorry`/`admit`/自定义 `axiom`/`native_decide`、`lake build --wfail`、12 道机械门禁（含抽象测试、形状检查、出处逐字校验）、`lake check --paranoid` 与 `lake comparator` 独立复核。

## Notes

### 每会话必读
1. `docs/agents/wayfinder-workflow.md`（本仓 wayfinder 唯一正本）
2. `docs/agents/issue-tracker.md`「Wayfinding operations」段（tracker 物理操作）
3. `AGENTS.md`（全 harness 唯一正本入口）
4. `docs/agents/delivery-discipline.md` 与 `docs/agents/generation-constitution.md`（碰代码图域文档）

### 图的两行声明
- **本图带实装**（决策+执行混合：7 项顶层决策已在 #2295 锁定，基础设施补齐、全量 108 课+答疑登记、蓝图锁死与各模块证明走图内子票逐项验收合入）。
- **本图到达即关**（一次寻路图；封顶后另开图裁定是否取代 `formal/Origin/` 边界正本并与 Rust 对拍）。

### 执行面与质量红线
- **模型分工与主控交接（用户 2026-11-23 确认）**：
  - 总规划、终版协同执行计划与后续主控：**Claude Fable 5.2**（SafeCode `73699e82-066c-45c9-b9c4-d1d3e7c1c269`），在 FM-09 完成后编制统一协同计划并接棒主控；
  - 盲写对撞、硬证明攻坚与异构对抗审计：**GPT-6.2 Astra** / **GPT-6.2 Sol**；
  - **实施时间闸门**：所有依赖 GPT 的双模型实施与对抗复审一律等待 GPT 额度恢复（`2026-11-24 09:39` 本地时间）后启动。
- **工具链与环境约束（v2 终版计划实测更新）**：Mathlib `v4.36.0` 已启用 Lean 4 `module` 系统，本包全部 `.lean` 文件须以 `module` 开头（`public import` / `@[expose] public section`，`List.Chain'` 已更名为 `List.IsChain`）；`FM-02` 代码位于工作树 `/home/workspace/.t3/worktrees/NewChanlun/t3-f01a145b-83fe37a7a2bbcc16`（分支 `feat/fm02-formal-math-bootstrap`，`38f65e920a`）；SafeCode `73699e82` 根分区剩 `8.0–8.1 GiB`（99%）；SafeCode 到本机 Mac（`7c88ea6d`）的 `full-access` 环境链接已实测可达，方案 A（SafeCode Fable 5.2 主控经链接派 Mac GPT）无需在 SafeCode 安装 `codex`，只需等待额度恢复（`2026-11-24 17:39 UTC` / `09:39 PST` / SafeCode `11-25 00:39`）后跑探针 A-3。
- **弹性资源策略（用户 2026-11-23 确认）**：哪里有就用哪里的。Mac 端 Mathlib 缓存/worktree 优先放 `/Volumes/AgentStorage`（107 GiB 可用）；SafeCode `73699e82` 用磁盘 `TMPDIR` 跑单工位与 `lake check`，若 `--paranoid` 复核超资源则弹性切 CI 或更大 Linux 节点。
- **质量红线（12 道门禁）**：版本钉死 `v4.36.0`、`lake build --wfail`、禁 `axiom`/`sorry`/`native_decide`/`unsafe`/`extern`/`implemented_by`/`partial`/`#eval`、公理白名单、`lake check` + `lake comparator`、声明哈希锁、抽象测试、形状检查、见证与反例齐备、垃圾值检查、出处逐字且非注校验、蓝图一致，加力度口径声明门与动力学假设门。
- **旧包隔离**：现有 `formal/` 冻结不动；生产 Rust `ForceL` 端点越界 bug 已单列 #2308，不混入本图。
- **当前主线次序（优先级，非边）**：`FM-02`（#2309 本地提交已验收待合入）与 `FM-09`（#2310 已关闭）已完成 → Fable 5.2 产出终版主控+GPT 协同执行计划 → 等 GPT 额度恢复（`2026-11-24 09:39`）并配通 SafeCode GPT 调用后，由 Fable 5.2 主控推进 `FM-03`（#2311）、`FM-04`（#2312）、`#2296` 盲写对撞冻结蓝图，再按 DAG 拆模块证明票（M0–M21 + M19b）。

## Decisions so far

- 环境与工具链实测完成（经 Fable 5.2 更正并本机复验）：锁定 `leanprover/lean4:v4.36.0` + `mathlib4` `v4.36.0` + 官方内置 `lake check` / `lake comparator` + Verso Blueprint，详见 [核查本机与 SafeCode (73699e82) 的 Lean 4 / Mathlib 缓存与 lean4checker 构建可行性 #2294](https://github.com/Newchanlun/NewChanlun/issues/2294)。
- 7 项顶层数学与资源决策全部锁定：决策 0 = 乙（原典考据+严格数学修复）、分叉 1 = 丙（级别规则接口+多实例）、分叉 2 = 甲（C 类命名假设+条件定理+反例）、分叉 3 = 追求动力学本质（MACD 仅代理，攻克结构内蕴冲量端点三难）、分叉 4 = 甲（全局闭区间重叠/严格越过离开）、分叉 5 = 甲（本图只交付纯数学包，封顶后另议名分对拍）、分叉 6 = 尽可能深（M19a + M19b 独立研究库）、资源 = 弹性跨端，详见 [一期数学底座与静态几何核 vs 在线因果层划界 #2295](https://github.com/Newchanlun/NewChanlun/issues/2295)。
- `FM-02` SafeCode 环境落地（本地提交待合入）：在 SafeCode `73699e82` 分支 `feat/fm02-formal-math-bootstrap`（commit `38f65e920a`）完成 Lean `v4.36.0` + Mathlib `v4.36.0` 预编译缓存（9,117/9,117）与 `formal_math/` 骨架，`lake build --wfail` 冷构建 3.8 秒零警告，11 个 Mathlib 符号 `#check` 与两条内核 `decide` 见证通过；确认需采用 Lean 4 `module` 系统，详见 [FM-02 补齐 Lean v4.36.0 + Mathlib4 v4.36.0 预编译缓存与 formal_math/ 最小包骨架 #2309](https://github.com/Newchanlun/NewChanlun/issues/2309)。
- `FM-09` 108 课全量正文与答疑扫描完成：覆盖 110 文件 38,595 行、1,604 条逐字引文台账、46 组形态学矛盾与修复方案及 14 处总计划修订（含抽象核改方向交替区间序列、9 段 3+3+3 规范进位、买卖点带分解参数、背驰拆分在线/事后、动力学聚焦第 33 课中枢回拉模型），产出位于 SafeCode `/home/workspace/fm/FM-09-*.md`，详见 [FM-09 扫描全部 108 课正文与课后答疑，产出原典断言、矛盾与可修复点全量登记册 #2310](https://github.com/Newchanlun/NewChanlun/issues/2310)。
- 终版《Fable 5.2 主控与 GPT 协同的缠论形式化总计划及主控交接手册（终版 v2）》已由 SafeCode Claude Fable 5.2 产出并落盘 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`（1,112 行，sha256 `19f5cf2ff2683e92fe243718b72dc0fb303e351fc755aaf7a7fb471f1201f67f`，19 处逐字引文 + 105 处引用位经 `verify_report.py` 机检通过），涵盖 FM-09 全部 14 处修订与 46 组修复点落位、第 33 课中枢回拉模型 M19b、16 道机械门禁、双模型盲写防泄题与非作者审计、SafeCode/Mac/CI 跨端调度、W0–W6 排期与明日接棒 Kickoff Prompt。
- 接棒前置拍板与额度恢复确认（2026-11-24 17:49 UTC）：Mac `codex`（`gpt-6.2-sol`）探针实测恢复；Mac `/Volumes/AgentStorage` 可用 110 GiB、`v4.36.0` 激活；用户已锁定 **P2 = 丙**（不扩容、单槽外移、同意清理 6 个已完成设计线程旧工作树腾约 1.8 GiB）、**P3 = 同意推送 `feat/fm02-formal-math-bootstrap` 并开 PR 关联 #2309**、**P4 = 同意两步方案**（先推 `evidence/2310-fm09-register` 供 Astra 抽审，通过后仅机读台账/名单/脚本入库 `main`，主册与附录绑 sha256 留仓外）；正式移交 SafeCode Claude Fable 5.2 顶层主控线程启动 W0。
- W0 接棒第一波（2026-11-24，SafeCode 主控线程 `t3-thread://v2/73699e82-066c-45c9-b9c4-d1d3e7c1c269/mcp:launch:b629ea9fdb1163dbbe10f5dd41198f8dbd1ff56cfd0879ad42ffa5be525e8f0b`）：跨机额度探针 A-3 通过（Mac `codex`，`gpt-6.2-sol`）；清掉 6 个旧设计工作树；FM-02 已推送并开 [PR #2314](https://github.com/Newchanlun/NewChanlun/pull/2314)；`evidence/2310-fm09-register` 已推（`4b75e60e9e`，`fm09-register/` 20 个文件）；新建十张子票 #2315 至 #2324 并按手册 5.2 接边；FM-09a 已派 Mac Astra `xhigh`，见 [#2316](https://github.com/Newchanlun/NewChanlun/issues/2316)；十六道门禁的数据形状定稿见 [#2312 评论](https://github.com/Newchanlun/NewChanlun/issues/2312#issuecomment-7140143526)；SafeCode `lake check` 首跑通过，读数见 [#2311 评论](https://github.com/Newchanlun/NewChanlun/issues/2311#issuecomment-7140357344)；探针 A-4 在 Mac 构建通过、`.lake` 落外置盘，内置盘余量下降待归因。Astra 对总计划的对抗审查（M6 唯一性缺独立切分判据、门禁 7 与 8 须拆声明期与证明期、Lake 沙箱遮住 `/home`、Verso Blueprint 只发布到 4.35.0）已写进 #2311、#2312、#2318 的票面。

- `FM-03` 基础设施原型验收完成（已关票）：SafeCode 3 次非 paranoid `lake check` 退出 0（~10m / ~2.0 GiB RAM）；Mac 共享只读 Mathlib 缓存第二工位增量仅 `2,796 KiB`（远低于 0.5 GiB，构建 6.785s）；实测 Verso Blueprint 因 `lean_vir` 缺 `allArts`/`allArtsTrace` 暂不兼容 4.36.0，拍定正式包留 4.36.0 先由 `formalization.yaml` 生成 JSON/DOT；确认 `lake comparator` 用 `permitted_axioms` 且 `definition_names` 留空，权威 `comparator` 与 `--paranoid` 交由 `#2315` Linux CI 实体 `.lake` 运行，详见 [FM-03 试跑 lake check / lake comparator、Verso Blueprint 与多工位共享缓存 #2311](https://github.com/Newchanlun/NewChanlun/issues/2311)。
- `FM-09a` 第二轮非作者抽审（2026-11-24，Mac `gpt-6.2-astra xhigh`）返回 **`VERDICT: BLOCK`**（累计两次 BLOCK 触发熔断，已标 `agent:blocked` 进 `held`）：四项机检 `bad 0`、24/24 文件摘要与 375+32 总体集合通过，但 K3、K9、禁用引文未清净（`081:222` 仍入 H503、`040:34` 替补本身为合并行）、`id=1071` 帖头错绑及 B-11/B-36/N4/N6/M16a/M16b 残留阻塞；已完成三条共用前提的直接实证核验（补查出 A1 层 4 处合并/跨帖行与 6 条跨日期帖头跳变），退回立项待补机械护栏与分拆收口，W2 声明包（`#2320` 至 `#2323`）与 `#2317` 继续冻结，详见 [FM-09a 原典登记册抽审 #2316](https://github.com/Newchanlun/NewChanlun/issues/2316)。
- `FM-04` 门禁第二轮非作者复审（2026-11-24，Mac `gemini-4-neon xhigh`，精确提交 `0b99173677`）返回 **`VERDICT: BLOCK`**（累计两次 BLOCK 触发熔断，已标 `agent:blocked` 进 `held`）：一轮 47 项对抗与 139/139 自测全绿、门 6a/6b/15 扎实，但新复现 7 项阻断缺陷（`s!"{'"'}"` 词法脱同步击穿门 2/3、`Option.getD`/`Function.const`/`True ∧` 击穿门 8a/8b/9、门 8b 4 类绕过、门 7a/9 误杀普通递归与 `deriving DecidableEq`、门 7a `isSort` 永久误杀 `[LinearOrder P]`、门 10 漏 `Rat.inv`/`Inv.inv` 且误杀 `Int`/`Rat` 正除数、门 7b 遇非结构归纳假设退 2）；已完成三条共用前提检验，退回立项待切 Lean 原生解析器与职责分层，详见 [FM-04 机器门禁实现 #2312](https://github.com/Newchanlun/NewChanlun/issues/2312)。
- `FM-10a` 多级表示与规范形唯一性原型完成（2026-11-25，已关票，`proto/2318` @ `1a7da771b6`，主控在精确 head 复跑构建通过）：票面接口（覆盖全程、每块有中枢、不到九段）下分解不唯一，八段来回的 `3+5` 与 `5+3` 并存，进位有界排不掉；唯一性来自另一条性质「块语言在每个起点至多定出一个终点，且尾部不再成块」，五个这样的候选都已在 Lean 里对任意序列证出存在且唯一；进位有界对唯一性既不充分也不必要，M6 卡片的前提须改；规范写在各级原始切点下标的有界表上，判同取各级切点表相等，证书不进判同；四处待裁定已带进 #2296，详见 [FM-10a 原型 #2318](https://github.com/Newchanlun/NewChanlun/issues/2318#issuecomment-7162047744)。
- `FM-09a` 第三轮（2026-11-25，Mac `gpt-6.2-astra xhigh`，被审 `77c6aa6eb8`）机读层与语义层均 `BLOCK`；主控不做第四轮同形返修，已起草闸门改形裁决（主册定性降为推论层输入、引文准入改两级封闭世界、门禁 11 只认带引号的完整出处），待非作者独审后生效，详见 [#2316 裁决草案](https://github.com/Newchanlun/NewChanlun/issues/2316#issuecomment-7161977825)。
- `FM-04` 二审七项经主控在 SafeCode 独立复现（四项真病灶、三项部分成立，BLOCK 成立）；门禁数据形状 v3 已定稿（硬门改封闭世界白名单、新增陈述范式门、启发式门如实分层），实现已派 Mac `gpt-6.2-sol high`，详见 [#2312 v3 定稿](https://github.com/Newchanlun/NewChanlun/issues/2312#issuecomment-7161329832)。
- `FM-03` 关票复核：`lake comparator` 实跑、`definition_names` 必红样本、`--paranoid` 首跑与蓝图退路脚本四项当时未做，已补成 #2315 的验收条件，详见 [#2315 评论](https://github.com/Newchanlun/NewChanlun/issues/2315#issuecomment-7160842055)。
- `FM-09a` 结项（2026-11-26，用户裁定，已关票）：按 BLOCK 定案，不改判；登记册主册与总计划手册定性为未过审的过程证据。留下三件产物：正文区准入表 790 条（两遍独立标注取交集，非作者实物审 PASS，`evidence/2317-tier1-candidate` @ `2031547003`，范围仅限正文归属）、六份审阅报告原文（权威输入）、勘误表（两轮 BLOCK 后降为不带权威的检索索引）。声明包只能把准入表内条目当硬证据，表外引文一律二级旁证；#2317 票面已改写为准入表与引文核对入库，二级引文提升与台账缺录正文行另立 #2336、#2337，详见 [#2316 结项评论](https://github.com/Newchanlun/NewChanlun/issues/2316)。
- `FM-04` 门禁分层由用户裁定重划（2026-11-25）：阻断门只留可信边界（门 1、2、3、6a、6b、15），语义检查降为不阻断的审阅报告；重划实现第四轮非作者审阅 BLOCK（项与战术精化器仍是开放世界），返修中，详见 [#2312 裁定](https://github.com/Newchanlun/NewChanlun/issues/2312#issuecomment-7164343103)。
- Mac 接管完成全部 W1 交付与独立审阅（2026-11-26，零调用 SafeCode Claude，Mac `gemini-4-neon-xhigh` + OrbStack Ubuntu `bwrap 0.11.0` + Lean 4.36.0）：
  - `FM-04`（[#2312](https://github.com/Newchanlun/NewChanlun/issues/2312)）：合并 `g-shape` 与 `h-autoparam` 经 R1 BLOCK 复现 2 项真实误拒、定点修复并推送 `origin/infra/2312-h-autoparam` @ `e277af4a55`，全新独立 R2 复审 **PASS**（`origin/evidence/2312-autoparam-review-r2` @ `0f181ff7ff`，53/53 mutants 全抓、229/229 precheck、25/25 U1、真实仓库七步自举全绿），已摘除 `agent:blocked`；待 `main` 落地后开纯净 PR 合入。
  - `FM-06`（[#2315](https://github.com/Newchanlun/NewChanlun/issues/2315)）：按评论 `7176006564` 六条硬要求重写为 `origin/infra/2315-ci-v2` @ `3e097f535d`（`pull_request_target` 无 `paths:` 过滤、非 `formal_math/` 快速路径、`run.py` + PR `lake check` + 两段隔离 `comparator`、只读依赖挂载、受保护环境 `formal-math-trusted-change` 放行），经 R1 BLOCK（`origin/evidence/2315-ci-review-r1` @ `44f002c98c`）修复 B1-B3/C1-C3 后由全新独立 R2 复审 **PASS**（`origin/evidence/2315-ci-review-r2` @ `17f1dd8043`，T1-T19 全绿 + 真实 Mathlib 全流程通过 + `PKG_UNCHANGED_OK`）；待合入 `main` 后补 GitHub 托管红绿实跑与 run 链接。
  - 其余 W1 交付确认就绪：`#2317`（`origin/infra/2317-admit-table` @ `7d0082ff6f`，7 轮校验 PASS）、`#2319`（`origin/infra/2319-chanexplore-enumerator` @ `b7924584ad`，PASS）、`#2324`（`evidence/2324-kernel-cases` @ `1febae9ef1`，PASS）。
  - [PR #2314](https://github.com/Newchanlun/NewChanlun/pull/2314)（`#2309` FM-02）：已追平最新 `origin/main` 推至 `72bf024cc6`（`ci-ok` 与 `DevSkim` 无失败）；当前受本机 `blackhole-egress-services` 容器 `unhealthy` 阻塞，待上游代理恢复后补跑官方 `pilot1742.external_review --attempt 3` 合入 `main`，再依次切纯净 PR 合入 `#2312`、`#2317`、`#2319`、`#2315`。

- **W1 基础设施 9/9 PR 全部落地 `main`（2026-12-04，最终基线 `31a5ce89f267cce58bc917ef864649ef500a9c1b`，W2 围栏解除）**：顺序合入 `#2347`（`37343d90f6`）、`#2430`（`94ab1a62e4`）、`#2431`（`633cacfe97`）、`#2443`（`734e446a7b`）、`#2444`（`1730696228`，关闭 `#2317`）、`#2446`（`6a3633fe59`，关闭 `#2319`）、`#2432`（`5153093da9`）、`#2449`（`71bee790fd`，关闭 `#2312`）与 `#2450`（`31a5ce89f2`，`#2315` 仓内代码完成、留待托管红绿实跑验收）。`main` 分支保护已按 `#2433` 切换为 `ci-ok` + `DevSkim`（App `15368`）加 pstack Shipping 独立非作者验证（`.agents/playbooks/shipping.md`），`deepagents/review` 已退役；已将最终基线与 `PLAN.md` §7 四项事实交接给 W2 主控启动 `#2296`。
- `#2296` 交付后续（2026-12-06，SafeCode 主控）：第六节未裁事项与九段一线开为子票 #2474（线段）、#2475（规范塔）、#2476（九段与级别递归）、#2477（noCapRule 上层语义）、#2478（动力学前件）、#2479（块极值与小转大）、#2480（扫描器循环收紧）、#2481（文档串清理）。判法按用户指示由数学决定：判例上的内核求值加结构定理淘汰候选，幸存不唯一的留参数。
- `#2481` 已关（2026-12-06）：`[020:58]` 引文归位到 `Center.zZone`，台账占位换成票号；PR #2483 合入 `2c75c6b88b`，语句锁零差分。详见 https://github.com/Newchanlun/NewChanlun/issues/2481#issuecomment-7446006410
- `#2478` 已关（2026-12-06）：B-17 六项前件里四项逻辑上多余，越沿只需推力衰竭与一致正回复，主干命题本身可证，背驰在现行陈述里不起逻辑作用；独审通过。改述另开 #2484。详见 https://github.com/Newchanlun/NewChanlun/issues/2478#issuecomment-7446443031
- `#2475` 已关（2026-12-06）：顶层查全部起点的旧条款在三条现行规则上都有无塔反例；顶层只查起点 0 时存在且唯一，接口律 15 格已证，现行四参唯一性规格被平凡谓词满足。处置：顶层条款改为只查起点 0，规格去掉自由参数，语句锁恰变两条；独审通过并加了限定（固定的是规范不是规则质量，新塔可以是空塔）。落地 #2486，前导段读法 #2487。详见 https://github.com/Newchanlun/NewChanlun/issues/2475
- `#2486` 已关（2026-12-06）：规范塔落地三张 PR 全部合入。#2488（`e309b4600e`）把 `IsLocalCanonical` 的顶层条款改为只查起点 0、`CanonicalUniqueSpec` 去掉规范谓词参数，语句锁恰变两条；#2490（`db5313de75`）把三条现行规则的存在唯一、15 格接口律与旧条款对照移入 `Chan/Proofs/`，语句锁零差分；#2492（`405fb24662`）同步台账。详见 https://github.com/Newchanlun/NewChanlun/issues/2486
- `#2479` 已关（2026-12-06）：块按奇偶、首段方向、高低点位置、净方向分成 192 个标签，24 类可行（含 6 类逆向块），默认九段与无上限规则 24 类全可达；原文没有把块极值不在两端与小转大配成判据；`SmallDivTriggersBigTurn` 与 `.reverseThird` 互不蕴含且相交。独审订正后采用。上层段列形状的合并分析与测量另开 #2493，#2476、#2477、#2487 等它。详见 https://github.com/Newchanlun/NewChanlun/issues/2479
- `#2477` 已关（2026-12-06）：无上限规则的三处行为在规范塔粗化出的上层段列上可达；候选修法归并为七个，结构性质（五项接口律、规范塔存在唯一、前缀稳定）与原文都淘汰不了，随机样本里分歧占 0.023%（塔深达 2 的输入里约 7%）。结论：默认保持主干现行，其余六个登记为可选读法，不改受锁声明。#2480 解除阻塞。详见 https://github.com/Newchanlun/NewChanlun/issues/2477
- `#2493` 已关（2026-12-06）：上层段列形状的合并分析。塔与背驰帧之间有真实的端点契约冲突（逆向块约占两成，真实行情可达），用较小的修法处理：`Seg` 追加真实端价、方向字段不动，落地 #2500；不改上层段的方向取法（#2320 裁定一不动），不设准入门（门二使塔几乎不产出），#2296 语义裁定第 4 项维持；上层段列不交替是常态；连接单元的接口登记为备选设计。详见 https://github.com/Newchanlun/NewChanlun/issues/2493
- `#2480` 已关（2026-12-06）：扫描器外层循环收紧到两个候选位置后与现行定义全域逐点相等，等价定理由 #2501（`93740f6a05`）移入 `Chan/Proofs/ScanLoopTight.lean`；主干定义体不改（改它要同时动受锁声明与五处证明，两种角色的 PR 不能同原子合入，收益只是一行代码）。台账由 #2504（`1dfeca99e7`）同步。详见 https://github.com/Newchanlun/NewChanlun/issues/2480
- `#2476` 已关（2026-12-06）：九段之后上一层记成一个单位（现行）还是三个单位并成核，正文（`033:16`）与结构性质都淘汰不了任何一种；现行相对 `033:16` 有表示缺口，但不算被淘汰。按判法不替原文选：新增规则实例 `cleanSplitRule`（三组都成核时切成三块，其余同现行），不替换 `carryNineRule`、不设默认，落地 #2515。某一组不成核时的三种处置（保持一块、等到每组成核、丢掉子窗）正文无话，后两种登记为备选读法；扩展触发的升级在上一层的表示无候选通过，维持现行；两种升级判据不等价，各自保留。详见 https://github.com/Newchanlun/NewChanlun/issues/2476
- `#2474` 已关（2026-12-07）：线段划分。主干现行主配置在 26 组判例里错 7 组（第 79 课五格、第 81 课两张 g 图）且已确认的段会被改写，出局；落地候选 `SegLand` 26/26，原始切片有效、延拓稳定、确定性、完整良构四项是定理，主干取笔输出的共端与双向几何也已证，补丁落地后对 `segmentBase` 无笔表前提。有内核见证「不改就错」的是五处；起价并列破哪个远端与主干原门相同（另一读法并列幸存，登记）；确认笔并入取闭包含、只并一次（严格包含版登记为备选）。延拓稳定指笔列向后延长，K 线追加重新取笔带笔表前缀前提。落地 #2517，以 #2500 第 3 步之后的主干为基线。详见 https://github.com/Newchanlun/NewChanlun/issues/2474
- `#2500` 已关（2026-12-07）：`Seg` 追加首尾价与段内证书，方向字段仍是起笔方向；背驰帧三条声明四处读点改读净价格方向（平端不算有方向）。五张 PR：#2512、#2516、#2518、#2521、#2525，走「先扩后迁再收」，没有摘模块、没有动门禁。主干有了定理：塔各层的段满足改写后的有向端点条件；基底真共端则各层真共端；基底与历史无间断绑定时各层可构帧；只改两价时成核、`zZone`、九段与无上限规则的切点不变（同级别规则委托子规则时带充分条件）。详见 https://github.com/Newchanlun/NewChanlun/issues/2500
- `#2517` 已关（2026-12-07）：线段主配置落地。主干的 `segmentTrace .main` 走定稿候选 `SegLand`，另三种配置逐点不变（#2522）；取笔输出共端且满足双向几何（#2519）；四项一般定理（原始切片有效、完整良构、确定性、延拓稳定）直接陈述在主干的线段函数上，对取笔管线与 `segmentBase` 不带笔表前提，26 组判例回归入库（#2526）；台账登记（#2530 的内容，主干 `604981ef2f`）。与旧主配置及两种并列读法的一致域定理留在 #2474 的研究目录。延拓稳定指笔列向后延长；取笔在 K 线级的稳定未研究。详见 https://github.com/Newchanlun/NewChanlun/issues/2517
- `#2515` 已关（2026-12-07）：九段三分规则入库。主干新增块规则实例 `cleanSplitRule`，与现行 `carryNineRule` 并列，不替换、不设默认（#2528）；规则级确定性、三段下界、五项接口律、规范塔存在且切点唯一，与现行默认档的关系（第 0 层切点行互为展开与合回的像；整塔切点表相等当且仅当现行塔已完成各层访问的块首都不触发三分；底层不超过 8 段时相等），以及升层后上一层在对应下标成核，都已是主干定理（#2529）；台账登记（#2532）。上一层成核不等于已结块。对照规则 `regroupRule`、`dropRule` 留在 #2476 的研究目录；三分规则下 #2477、#2479、#2493 的同类读数没有另量。详见 https://github.com/Newchanlun/NewChanlun/issues/2515
- `#2487` 已关（2026-12-07）：前导段读法。首三段不成核时前导段怎么处理，所核原文选不出唯一读法；现行不切与吸收前导都满足全部结构性质，并列保留，主干已有的九段、无上限、九段三分规则是吸收型入口，同级别规则固定在不切。把不成核的前导记成完成块出局（完成走势必含中枢）；前导作为不含中枢的连接单元、前导留在本次分解之外两种读法幸存，但要改塔的接口，登记为未落地的备选。共端交替折线上找得到首核时前导至多一段。落地 #2539：给同级别规则补一个吸收型入口的并列实例，不替换现行、不设默认。详见 https://github.com/Newchanlun/NewChanlun/issues/2487
- `#2484` 已关（2026-12-07）：B-17 改述。「背驰回拉中枢」在本包里是经验假设，不是定理：主干定义推不出它（盘整背驰与两中枢趋势背驰各有内核反模型），它也不是只能空真成立。旧命题对任意背驰判据都可证、背驰在其中不起作用，删去；新命题 `DivReturnsToCenterHyp` 取原文字面的形状（背驰判据与最近枢配准成立，则之后有价格越过或触及离开侧核沿），不带推力或回复前件。推力衰竭加一致正回复是越沿的一组充分条件，不是必要条件，已是主干定理。三种经推力预算的桥接假设登记为机制型备选，不入主干；`033:26` 的局部比较论证未接通。三张 PR：#2537、#2541、#2543。详见 https://github.com/Newchanlun/NewChanlun/issues/2484
- `#2539` 已关（2026-12-07）：同级别规则的前导搜索实例入库。主干新增 `sameLevelSearchLeadRule`，与现行 `sameLevelRule` 并列，不替换、不设默认（#2540）；确定性、三段下界、五项接口律、规范塔存在且切点唯一，目标深度 0 上塔非空当且仅当从起点找得到核，与现行规则的一致域充要定理，以及共端交替折线上找到的首核在当前位置或下一位置，都已是主干定理（#2542）；台账登记（#2549）。同族其他写法留在 #2487 的研究目录；连接单元读法与后缀读法未实现。详见 https://github.com/Newchanlun/NewChanlun/issues/2539

- `#2323` 已关（2026-12-07，FM-10f）：46 组台账与 `Chan/Audit/Literal/` 四个文件的三条验收在主干 `74f4d38f7e` 上满足；交付时 3 处指定引文不是正本连续原话，连同 35 处叙述引号与 13 处过时表述由 PR #2553 修订，合入前 673 处指定引文全部核为连续原话；问答同行的 21 处摘句依 #2316 的分层保留为二级旁证，不作提升。7 组 11 个字面命题的否定证明入库转 #2558，其余文档串引文复核转 #2559。同日为四张冻结前置票的遗留开出 #2555（方向读取）、#2556（背驰与极限五处未定）、#2557（分离路径回归入库）、#2558、#2559、#2560（笔解析器不变量）。详见 https://github.com/Newchanlun/NewChanlun/issues/2323#issuecomment-7468913453

- `#2556` 已关（2026-12-07，背驰与极限五处未定）：五处都不改受锁定义。创新极值的参照集原文未定，四种读法并列登记（`037:20` 只要求创新高，未指定参照；真实趋势窗上现行读法与另一读法也分歧），并答复了裁定留的问题：创新极值不蕴含出核。内部反转支现行只经再离窗返回，研究稿建议的改法不采纳（两枢间多段连接时取末段与取整段结果相反，原文未定），登记三个未定点。区间套保留现行，三种钉在当下的写法已证等价，建议另加派生谓词。有界终结三种规格并列，跨层常数界是更强的规格而非错的规格；「指定层活性加九段封顶推出有界终结」原命题未证。小转大不接进 `firstPoint`（`053:28`）。留给 #2296 冻结时定的五件事见结论。入库与登记转 #2565。详见 https://github.com/Newchanlun/NewChanlun/issues/2556#issuecomment-7469708900

- `#2555` 已关（2026-12-07，方向读取）：三个读取点都不改受锁定义。离开段保留收笔（#2320 裁定四的 S2）；连接段与触边段原文没有能区分各读法的判例，并列登记。研究稿把若干读法列为淘汰，依据只是主干两个定义合在一起互相矛盾，这说明其中之一要动但不说明动哪一个，不构成淘汰。已证：起笔等于收笔当且仅当切点差为奇数；衔接交替律（回应 #2320 裁定一第 1.6 节登记的待证定理）；七个读取器的逐对一致域表与四个分歧下界（3、4、9、10 段）；连接段方向门逐段而力度窗整段，两座规范塔上各读法放行与拒绝相反；偶数触边块上在线震荡买卖点为真时确认版必为假。另有四条与读法无关的结论：三族同级别规则的深度 1 分解与 `noCapRule` 的任意深度分解上一类买卖点恒为假。`F2` 的结构不改，塔上性质的定理须带提取等式或衔接条件。留给 #2296 冻结时定的四件事见结论。入库与登记转 #2570。详见 https://github.com/Newchanlun/NewChanlun/issues/2555#issuecomment-7470586337

- `#2557` 已关（2026-12-07，分离路径回归入库）：PR #2563 合入主干 `ffa1f20a52`，#2320、#2321、#2322 三个声明包独审里的分离见证与收口证明改写为主干定义上的回归，入库 11 个文件、公开定理 228 条；`maSignedArea_eq_endpointDiff` 以补了前提的陈述入库并附倒窗反例；`penPivots` 是 `scanLocalFractals` 子列的性质入库。三轮非作者核验，第三轮 `PASS+NOTES`，其后按机械重绑定豁免合入。详见 https://github.com/Newchanlun/NewChanlun/issues/2557#issuecomment-7470737755

- `#2322` 已关（2026-12-07，FM-10e 声明包丙）：票面两条验收满足（81 对对撞表覆盖：等价 31、分离 43、未定 7；力度四参数与五条假设齐备、无默认值）。分离路径由 PR #2563 改写为现行主干定义上的回归，18 条历史定理与另 16 组见证各有回归；手册 3.4 要求的审计分流与台账登记未随该 PR 完成，并入后续的台账 PR。31 对等价没有 Lean 证明，裁定不补证（两份盲稿已被融合稿取代），今后只能写「对撞报告判为等价，未经 Lean 证明」；盲写程序的偏离照实记录、不重做。交付的 158 个声明中 152 个不变、5 个定义体被改、1 个被替换（`DivReturnsToCenterStmt` 可证且不需要背驰，故换成可被反模型否定的 `DivReturnsToCenterHyp`）。留到冻结前的 L1 至 L6 已由 #2555、#2556 出结论，都不改受锁定义；其余未做、仅纸证或仅仓外证出的事项逐项列入 #2296 冻结输入。详见 https://github.com/Newchanlun/NewChanlun/issues/2322#issuecomment-7471106708

- `#2320` 已关（2026-12-07，FM-10c 声明包甲）：五项验收里第一项（86 对对撞表覆盖：等价 46、分离 37、未定 3，三对未定均有裁定并落进交付分支）与第五项满足；第二项，历史 30 条分离定理在 PR #2563 的 44 条现行回归里都有对应，13 个整组无漏组，另补了历史文件缺的各组，但手册要求的双臂审计分流与台账登记未全部完成，并入后续的台账 PR；第三、四项的盲写程序有偏离或证不全，照实记录、不重做。46 对等价裁定不补 Lean 证明，引用时只能写「对撞报告判为等价，未经 Lean 证明」并保留比较域的限定。交付的 183 个声明都在主干，12 个被直接改过。`F2`、`F3`、`F7` 归 #2555 的结论；途径二的完整策略矩阵与重组见证、裁定二第 2.4 节义务 3、U-3 的取舍等列入 #2296 冻结输入。详见 https://github.com/Newchanlun/NewChanlun/issues/2320#issuecomment-7471139765

- `#2321` 已关（2026-12-07，FM-10d 声明包乙）：三条验收满足（41 对对撞表覆盖：等价 23、分离 15、未定 3，三对未定均已裁定落地；分离路径经 PR #2563 以现行定义上的回归入库，找回的 599 行历史回归原件 92 条断言一并入库；M10 方向必填；M11 两类分型分立，子列定理入库）。23 对等价裁定不补 Lean 证明；盲写程序偏离照实记录、不重做。裁定登记的十项后续：`R-1` 至 `R-4`、`R-9` 是已裁定保留的边界现象，已在台账 B-7 登记（PR #2562）；`R-5` 预算充分、`R-6` 各不变量与 `R-10` 已在仓外证出并经独审确认，入库归 #2560，其中唯一性结论带前提（无包含、相邻局部分型均能成笔）；`R-7` 的两条字面命题归 #2558；`R-8` 回归原件已入库。裁定第 5.2 节里三条基底关系与输出对偶未见一般证明，列入 #2296 冻结输入。详见 https://github.com/Newchanlun/NewChanlun/issues/2321#issuecomment-7471164849

- `#2560` 已关（2026-12-07，笔解析器不变量）：七项结论全部成立并入主干（PR #2571，`beca2bbd4b`）。`saturatePivots` 的 `2n²+1` 预算充分：对任意线性序价格类型、笔规则、合并 K 线列与破平策略，从解析器实际折栈得到的锚链出发，成功修补至多 `2n²` 次，返回的链已到 `penRepair` 的不动点，因而满足声明式饱和；无额外输入前提，定义不需要改。不动点到声明式饱和是单向的，上界是否紧没有证。INV-1、INV-2、INV-P1 至 INV-P3 与状态判据成立；T-U1-2 与 `R-10` 的唯一性是同一条任意规则定理的两个特化，前提是输入无包含、相邻局部分型均能成笔。`Pen.lean` 的预算注释已改为指向定理（PR #2574）。详见 https://github.com/Newchanlun/NewChanlun/issues/2560#issuecomment-7471621889

- `#2565` 已关（2026-12-07，背驰与极限五处的入库与登记）：#2556 的研究稿与独审补证共 91 条公开定理与见证入主干（PR #2568，`f9ea058a94`），候选读法是带参数的定义，放在 `Chan.Proofs.DivergenceLimits*` 专属命名空间与 `ChanTest/`，不进 `Chan/Defs/`。`confirmedCase?` 与两个区间套谓词的文档串、台账 B-15、B-18、B-20、B-21、B-24 的登记由 PR #2574（`92813154b5`）完成，只改文档串与台账，声明锁零差分。同一个 PR 还把 #2320、#2321、#2322 的分离见证（清单 41 项）登记进 13 个台账条目，补上 #2557 关票时漏下的登记。详见 https://github.com/Newchanlun/NewChanlun/issues/2565#issuecomment-7472533661

- `#2558` 已关（2026-12-07，字面层否证入库）：7 组 11 个字面命题的否定定理入库（PR #2561），台账这 7 组的实际审核状态改为「已否证」；#2321 裁定 `R-7` 的两条字面命题（`077:40` 全称唯一性、`091:28` 任何当下）入库在独立模块 `Chan/Audit/Literal/MainlinePen.lean`（PR #2569，声明锁新增 2 个条目），它们的否定入库在 `Chan/Audit/Math/MainlinePenRefutations.lean`（PR #2573）。否定的是相对主干 `ValidPenDecomp`、`penOnlineState` 的字面读法，与 #2560 带前提的唯一性不矛盾。台账 B-7 修订句收尾随 PR #2578。详见 https://github.com/Newchanlun/NewChanlun/issues/2558#issuecomment-7476996108

- `#2570` 已关（2026-12-07，方向读取的入库与登记）：#2555 的研究稿与独审补证共 89 条公开定理与见证入主干（PR #2576，`9e658f8ed2`）；`Decomposition` 收笔字段、`firstPoint`、`divJudge`、`oscillationPoint` 与两条确认版声明的文档串及台账 B-1、B-4、B-13、B-19 的登记由 PR #2578（`2a84466a7c`）完成，声明锁零差分。核验中订正并须在后续引用时守住的口径：与主干逐点相等的五条定理给的是充分条件；镜像等变里的读取器等变是充分假设，`c9_mirror` 没有该前提；`divJudge` 不依赖的是连接段下标，仍依赖离开段下标；偶数块起收反向以从塔成功提取为前提。至此 #2320 至 #2323 四张冻结前置票及其全部后续票（#2555 至 #2560、#2565、#2570）均已关闭。详见 https://github.com/Newchanlun/NewChanlun/issues/2570#issuecomment-7476993430

- `#2597` 已关（2026-12-08，二类买卖点入口）：现行 `secondStrength?` 及两个布尔投影不改，冻结时限定为「已有本级一类点之后的二类点」子入口；本级一类点为假时它返回空，这个空值不表示该级别没有二类买卖机会（`053:28` 明说小转大可以没有本级一类点而仍有二类点）。按用途淘汰四项：把现行入口当全称定义；把两个小转大事后谓词当在线入口（只换未观测到的后缀结果就翻转）；把去掉中阴门的变体当同一级别同一阶段的严格二类标签（`101:42`）；把纯形态入口当全称定义。研究稿六个候选与独审补出的三个候选并列登记，正文没有选定唯一的锚；五条未定事项列入 #2296。受锁声明改动为零，本次不新增受锁入口。定理与见证入库转 #2604。详见 https://github.com/Newchanlun/NewChanlun/issues/2597#issuecomment-7486101150

- `#2296` 冻结收尾结论已出（2026-12-08，票未关，是否关票由票主定）：本票已收窄为证明阶段的声明基线。基线是主干 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37` 上的声明锁（3564 条，SHA-256 `20b6a9b35e37a6682d9355c8f33116b5f5c092883f99bd533ebb784541ecff9b`）、三个声明目录与两份台账；非作者封闸复核（`gpt-6.2-astra`，`xhigh`，封闭清单五条）裁定 `PASS`。按票面原文，三条验收依次是满足、部分满足、不满足，没有满足的部分由 `#2598` 承接。冻结输入第一类十二条都不改受锁声明：`F2` 维持现状，二类点入口按 `#2597` 限定为已有本级一类点之后的子入口，其余并列登记或登记为部分待选。16 个带备注声明的使用条件照录在结论里。此后改受锁声明一律走 `decl` 角色的 PR 与非作者声明评审。结论见 https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637 。

- `#2604` 已关（2026-12-08，二类买卖点入口研究的定理与见证入库）：PR #2610 合入（`642a0f865894b54d8108c61c073e5176111a75ea`），9 个新文件、78 条公开定理（`Chan/Proofs/` 47 条，`ChanTest/` 31 条），声明锁零差分。候选入口是研究定义，不进 `Chan/Defs/`。12 处与主干私有声明同题的辅助按票上的补充裁定保留为新文件里的私有声明，PR 正文逐名列对照。
- **W3（公共底座与流程校准）五张票已关（2026-12-08）**：`#2590`（FM-12）、`#2591`（FM-13）、`#2592`（FM-14）、`#2593`（FM-15）、`#2596`（首批状态机定理）。入库五张 PR：#2600（`703d9e2c18`，M0 至 M4 的 133 条基础定理）、#2607（`47b8cdd626`，走势类型版底部与顶部构造、三阶段的五个声明入锁）、#2617（`dd7932dbf7`，93 条定理：段与折线、段表小模型、笔四状态、三阶段）、#2620（`a6d35343b5`，整段走势阶段读取的六个声明入锁，声明锁 3664 条，台账 B-7、B-27）、#2621（`37cb70ab3d`，43 条定理与 10 条判例）。各票的逐项对账见各票的结论评论（经非作者核对后发布），汇总与阶梯读数见 https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7500953094 。要点：（1）小模型定理按端点序型的归约证出，区间表的小格是 `Fin (2n+1)`，段表的小格是 `Fin (4n)` 且要固定方向与来源骨架。（2）`091:34` 连接表的字面读法在主干 `penOnlineState` 上有内核反例（延伸追加一根合并 K 线后直接到反向延伸）；带结构前提 `oneEvent091` 时状态要么保持不变、要么按六种连接之一改变。「追加一根后不落到反向的构造状态」的四条全称命题被内核反例否定，整列是 `klineNormalize` 的输出时成立，以追加一根原始 K 线为时钟时从延伸出发的两条不成立。（3）`108:14`、`108:36`：固定观察起点的构造结局与三阶段已入锁；整段走势的阶段读取带显式策略（最近点策略，或带调用方传入选择函数的活动策略），因为主干现行定义下两次不同起点的构造可以同时在进行，原文没有说此时由哪一次决定阶段。两侧不同时有构造在进行时，任何忠实于按构造过程划分的读数都等于活动策略的读数；没有重叠的构造时，最近点策略与任一活动策略返回的可选起点相同。（4）阶梯读数：第一级（`gemini-4-neon`）尝试 205 条、证出 201 条（其中 14 条第二次尝试才证出），未证出的 4 条是陈述为假（有内核反例，加规范化前提后另四条证出）；第二、三级尝试 0 条；冻结内另有 68 条是移植或照抄，不计读数。
- `#2296` 已关（2026-12-08）：冻结收尾结论（见上）发出后票一直开着等票主决定。票主（用户）在 W3 线程说「你觉得能关就关」，W3 主控核对收尾结论的三件事、封闸复核 `PASS`、差额由 #2598 承接之后关票，记录见 https://github.com/Newchanlun/NewChanlun/issues/2296 的关票评论。收尾结论里十六个声明的使用条件、带进证明阶段的义务与 #2598 的七项差额照旧有效。至此计划附录批次表的批 0（W3）与它的进入条件都已关闭，W4 按批次表从批 1 起。
- **基础设施票 `#2633`、`#2634` 已开（2026-12-08，不计入 W4 退出条件）**：`#2633` 是研究库（独立 Lean 包，暂名 `formal_lab/`，在 `formal_math/` 之外，单向依赖 `formal_math`）及其入库门槛、台账与主控入口；`#2634` 是小模型出题环（段表上的序型真值表引擎，加证伪、分离、去前提、出题四个入口）。由 SafeCode 评估线程承办，不改 `formal_math/` 下任何文件；做成之前各波次照现行做法走。
- **证明范围追加三项（2026-12-08，评估线程提出，用户在 W4 线程答复「要」）**：(1) FM-21、FM-22 收口时加「塔的移位」定理组：层深一致的规则下，塔的上层等于在粗化序列上重新起塔；并对三个规则实例分类是否层深一致；先做小模型探针。(2) 基底线 FM-30 至 FM-33 各带一条「最小确认延迟」读数：使 `Chan.Defs.Path.DelayedCausal` 成立的最小延迟与再少一步不行的见证，或延迟无界的见证。(3) FM-61 的陈述形状按精化映射提前起草（不锁），并探一次笔与线段现行定义是否有有限状态的增量实现。这三项是目标，不是已证事实；写进各票待证清单时照八步走，FM-30（`#2623`）的一条随补充陈述一轮做，其余各票建票时写入。另有两项报告形式的建议由 W4 主控在退出报告里照做：按引用图列「承重定理」清单；把各票结论里「登记为未解决」的条目收成一份开放障碍清单。
- **W4 批 1 四张票与审计线六张票已关（2026-12-08）**：批 1 是 `#2622`（FM-20）、`#2623`（FM-30）、`#2624`（FM-40a）、`#2625`（FM-40b），入库 PR #2635（`f8464b4779`，四票证明）与 #2643（`285b25acc9`，补充陈述）；逐项对账见 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7511561934 、https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7511563321 、https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7511564716 、https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936 。审计线是 `#2626` 至 `#2631`（FM-80 至 FM-85），入库 PR #2636（`ce46b9dbd5`，B-1 至 B-14）、#2637（`dbb91e0dbb`，B-15 至 B-46）与台账登记 #2646（`fc426d3098`）；逐项对账见 https://github.com/Newchanlun/NewChanlun/issues/2626#issuecomment-7513066323 、https://github.com/Newchanlun/NewChanlun/issues/2627#issuecomment-7513069587 、https://github.com/Newchanlun/NewChanlun/issues/2628#issuecomment-7513072625 、https://github.com/Newchanlun/NewChanlun/issues/2629#issuecomment-7513075475 、https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7513078608 、https://github.com/Newchanlun/NewChanlun/issues/2631#issuecomment-7513081853 。各票没做成的条目写在各自对账评论的「留给后续」或未决项里；三项台账问题（B-27、B-30、B-39 的目标状态，B-10 的验收口径，已否证组的 `delivery_state` 写法）记在 https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486 ，未裁。结论以各票对账评论为准。
- **W4 批 2 三张票已关（2026-12-08）**：`#2649`（FM-21）、`#2650`（FM-31）、`#2651`（FM-40c），入库 PR #2655（`93e86d5585`，44 条冻结陈述与 60 条判例）。逐项对账见 https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7521345038 、https://github.com/Newchanlun/NewChanlun/issues/2650#issuecomment-7521349151 、https://github.com/Newchanlun/NewChanlun/issues/2651#issuecomment-7521353205 ，各票的部分完成与未决项写在对账评论的「留给后续」；结论以对账评论为准。#2649 登记了一项开放问题：现式规范塔锚在起点 0，是否需要允许跳过前导段的塔语义，收进 W4 退出报告的开放障碍清单。
- **W4 批 3 已建票（2026-12-09）**：`#2667`（FM-22）、`#2668`（FM-23）、`#2669`（FM-50）、`#2670`（FM-32），前驱均已关闭。FM-22、FM-23 的塔的移位与 FM-32 的最小确认延迟已写进各票待证清单。

## Not yet specified

- M6 核心定理的新前提、规范进位下块何时算完成、九段进位后如何重新起块、成核三项是否含块首段（#2318 已给读数，在 #2296 与 M7 声明包里裁定）；
- Mac 内置盘余量对多工作树并发的约束（探针 A-4 归因中）。

## Out of scope

- 修改、重构或清理现有 `formal/`（`Formal` / `Phase2` / `Tlayers` / `Strict` / `Foundation` / `Origin`）；
- 交易账户、风控、策略状态机、JSON IO、Rust 扫描镜像（生产 ForceL bug 归 #2308）。





































