# AGENTS.md

用简体中文回复和写文档。本文件是所有 harness 的正本入口，`CLAUDE.md` 仅作兼容指针。skills 正本在 `.agents/skills/`，`.claude/skills` 是投影。

## 项目与入口

NewChanlun 是以缠论为核心的量化交易系统。四大支柱与里程碑见 `docs/ROADMAP.md`；现役 Lean 4.36 形式化在 `formal_math/` 与 `formal_lab/`，词汇在 `CONTEXT.md`，架构决策在 `docs/adr/`。旧 `rust/`（含 `theta_v0`）、`s_session/` 与旧版 `formal/` 已随 #2826 归档退役，见 `.chanlun/archive/LEGACY-RUST-FORMAL-ARCHIVE.md`。

沿用两条开发基础设施：

- **pstack** 提供工作方法、Babysit 和 Shipping。PR 合入使用仓内 [Shipping 扩展](.agents/playbooks/shipping.md)。持续优化走 Hillclimb，先立可重复基线，一次验证一项改动。
- **Matt 的 wayfinder / Sandcastle** 管票、图与隔离实施。入口为 `docs/agents/wayfinder-workflow.md`、`.sandcastle/README.md`；巡航用 `/graph-run <图号>`，决策流程见 `.sandcastle/docs/graph-engineering.md`。

Deep Agents [执行队列并交付 draft PR](.sandcastle/deepagents-pilot/EXECUTOR.md)。合入由主控走 Shipping。

## 合入与人工确认

- 普通 T/P 决策与 SPEC 均经起草、非作者独审 PASS 后由代理裁定并记账。BLOCK 返修，缺有效独审不放行，不设人工批准门。
- 合入 `main` 走 pstack Babysit 和 [Shipping](.agents/playbooks/shipping.md)，`main` 保留 `strict: true`。合并队列（#1926）只在 Shipping 规定的独立落地门就绪后启用；启用后经队列入队，除 Shipping 列出的严格路径外入队前不必追平，由独立落地门、`ci-ok` 里的合并组守卫与队列在合并组提交上重跑的必需检查把关。未启用时分支须追平 `main`。两种情况下，精确 head 上的 `ci-ok` 和 `DevSkim`（GitHub Actions App `15368`）都须通过。非作者独审须给出绑定 `head_sha`、`base_sha`（与 `main` 的 merge-base）、`base_branch` 和 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES`，并写机器可读的结论行（格式见 Shipping）。
- 工蜂与执行器只开 PR，不合入、不入队、不开自动合入。合并队列生效时，代理按 Shipping 用 GraphQL `enqueuePullRequest`（`expectedHeadOid` 为已审 head）入队；未生效时执行 `gh pr merge <pr> --repo Newchanlun/NewChanlun --squash --match-head-commit <SHA>`。再读回 PR 的合入状态，确认合入的 head 是已审 head、squash 提交已进入 `origin/main`。
- 人工确认只适用于实盘下单与资金、密钥与凭证。精确路径见 [Shipping](.agents/playbooks/shipping.md)。代理可按授权更新 CI、ruleset 和分支保护配置并报告，但不得降低必需检查、关闭 strict、在独立落地门就绪前启用合并队列、加 bypass 名单、把合并队列改为 `HEADGREEN`、非 `SQUASH` 或每次多于 1 条、从 `ci-ok` 撤掉合并组守卫，也不得使用 `--admin` 绕过保护。

## 底线

- 不为基础设施改缠论或交易判据。靶向验证差异面，全量仅留重型验证窗口；共享工作区的测试计数注明并行改动影响。独审须非作者、独立进程、只读证据，可与作者同模型。
- macOS 本机不跑 `cargo`、`rustc`，Rust 验证走 CI、Boat 或远端。编排者粘贴 shell 命令时期望逐字执行。保护其他人的未提交工作；破坏性 Git 操作先备份和只读预检。不泄露凭据，不伪造签名、权限或审查结果。
- 过程证据、运行日志与临时构建放 `/Volumes/AgentStorage`，按 `.sandcastle/CODEX-CHILD.md`「一次收齐交付材料」绑定版本、摘要和可读取实体。旧仓内报告仍可验证；历史纪律恢复见 `.chanlun/review-results/ARCHIVE-INDEX.md`。产品教义、ADR、操作入口和测试 fixture 留仓。

## 领域教义与文档层名分

涉及领域判断或裁定时，起草者与独审者读 `docs/agents/doctrine-rules.md` 完整条文，不用以下摘要代替限定词和举证门。

- **缠论教义正本**在 `.chanlun/definitions/`。原文管语义，现役新线 Lean（`formal_math/`、`formal_lab/`）管原文未讲的边界，生产代码只有否决权。旧 `formal/Origin/` 已随 #2826 归档退役。裁定落定义文件并附受影响代码行号；注释中的分歧必须带票号。
- **收敛通则 #799** 禁止同一判断以宽松档接管严格档失败。**总缝规则 #804** 要求同一判定每级一致，级别只作为输入值；用同输入同输出的测试锁证明，例外须按完整条文举证。
- 原始博文 `docs/chanlun/text/blog/` 优先于编纂版 `docs/chanlun/text/chan99/`，后者优先于思维导图 `docs/chanlun/text/mindmaps/`。「课号:行号」只认博文正本，援引须核行号、逐字、作者归属和行内注。
- 推论层 `analysis/` 与 `docs/` 散件的主张须搬进票里重过推理链、现场标溯源；裁完落定义、ADR 或 `CONTEXT.md`。正本不回引推论层，历史推论不追溯改写。旧 `AGENTS.md:<行号>` 引用按 doctrine-rules 头部基线查。
- 正式 goal 事件写法见 `.chanlun/goals/SCHEMA.md`；裁定 PDF 入链见 `docs/formal-chain/INDEX.md`。

## 派发与开工纪律

- 主控使用当前会话模型，负责规划、执行或委派、整合和验收。子代理默认继承模型；有明确独立收益才拆分。Sandcastle 模型配置见 `.sandcastle/main-model.mts`。合入由 pstack 的独立验证者验收。
- 用户已常驻授权派发，无需逐次询问；当前任务明确禁派或限制角色时遵从该限制。派发写清职责、边界和验收，不覆盖其他 owner 的工作。
- 实质工作承接已有 ticket 和授权。同范围已获执行授权不再等点头；新工作缺授权时先准备建议。读文件、查状态、回答已知事实和单条配置修改不必挂票。
- **开之前先搜（两路，缺一不可）**：建票前查 `gh issue list --search "<关键词>" --state all`，再查 `rg -n "<关键词>" analysis/ docs/ .chanlun/`；同一工作复用已有票。tracker 为 `Newchanlun/NewChanlun`，操作和票型见 `docs/agents/issue-tracker.md`。
- 需要流程 skill 时读 `.agents/skills/<名字>/SKILL.md`。交付精确版本、相关验证和剩余依赖，不把分派或通过局部检查当作完成。分支与自动化以 main 为基线，代码名分见 `docs/adr/0004-generation-constitution.md`「现行名分与现役线」。
- 仅 `research/chan` 内 `math_program/` 的数学探索适用[研究总纲](docs/math-program/MASTER_PLAN.md)与 [ADR 0080](docs/adr/0080-math-program-two-speed-research.md) 的豁免：研究者平等协作，子代理可自主选题、直接交流、相互邀请和递归组队，无须逐级请示、先挂票、走 Wayfinder/pstack 或逐项提 PR。研究主控负责综合与共享资源协调。按[工程保障](docs/math-program/ASSURANCE.md)遵守单写和资源边界，正式采信时登记、核验并独审。此枝永不整枝合入 `main`；任何主干写入、教义修订、正本升格或生产消费均恢复原有审查、Shipping、CI 与仅两类人工确认条件（实盘下单与资金、密钥与凭证）。
