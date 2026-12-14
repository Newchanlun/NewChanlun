# ADR 0080：采用双速数学研究范式并登记 research/chan 长期推论容器枝

> 正本：本文件裁定 NewChanlun 新数学研究总计划的分支名分、三通道隔离边界、ADR 0076–0079 适用范围承接与 W5 遗产切割规则；不改交易规则、实盘通道或生产参数。
> 最后裁定：[#2819](https://github.com/Newchanlun/NewChanlun/issues/2819)（2026-12-13，承接 12 月 12 日的探索豁免，修订第 2、3 项：研究者平等协作，分离科研目标与工程保障）。前次修订 [#2815](https://github.com/Newchanlun/NewChanlun/issues/2815)；原裁定 `#2801`（2026-12-11，基线 `origin/main@c5f22be38e`）。
> 受影响代码清单：本 ADR、`AGENTS.md`、[总纲](../math-program/MASTER_PLAN.md)、[已有问题与判据](../math-program/QUESTIONS.md)、[工程保障](../math-program/ASSURANCE.md)、`README.md` 的现役文档范围及 `tests/test_retired_references.py` 的谱系引用检查。冻结附件、`main` 禁入 `math_program/` 的守卫和 `formal_math/`、`formal_lab/`、`rust/` 代码不变。

## 决策背景

原图 `#2753` 同时混装 W5 主线收口、四条已裁并行研究轨与小模型出题环，并以软件工程的 Issue / PR 瀑布驱动数学探索；同时，其依赖的 v3.1 总计划草案不在 `main` 树内，违反 [ADR 0004](0004-generation-constitution.md)「`main` 为唯一现役线与单源入口」的纪律。经四轮跨模型数学对撞与 Lean 4.36.0 实证，核心结构问题（一类点可达性与选锚时钟、序锥图册表示、来源条码闭包、多重赋格整数流与折叠拓扑）需要允许竞争定义、快速反例证伪与 Statement-first 探索的独立研究环境，而可信数学正本与生产代码必须继续保持零妥协的审查与 CI 防线。

## 裁定内容

1. **修订 ADR 0004「现役线与工位」**：在保留 [ADR 0004](0004-generation-constitution.md) 第 47–48 行「`main` 是唯一现役本地线、远端默认分支与自动化基线」的前提下，新增登记 **`research/chan`** 为同仓独立**长期推论容器枝**。该枝不是第二条现役线，不承担 CI、发布或 ancestry 判据；其内容属 [ADR 0012](0012-inference-layer-document-naming.md) 推论层，不得直接引作教义或 ADR 依据。`research/chan` 相对 `main` 仅允许写入 `math_program/` 目录，仅在本地开发，**永不整枝合入 `main`**。唯一推送目标是经核实为私有的备份远端 `research-backup`（`Newchanlun/NewChanlun-research-backup`），严禁推送至公开主仓 `Newchanlun/NewChanlun`。只读快照经 Tailscale 私网用增量 `git bundle` 分发。
2. **研究目的与自主权**：`main` 的[总纲](../math-program/MASTER_PLAN.md)是唯一科学总纲，原典形式化与理论发现并行。研究者自主选题、直接合作，可以重新组队、递归邀请同伴，或独立质疑发起者的假设。派出关系不构成学术等级。唯一研究主控综合各线成果，协调共享资源与对外交接，保留研究枝单写、重型调度和可信核验职责。研究枝仅通过 `PIN.md` 钉选 `baseMain` 与总纲提交号，不另立总纲。`main` 单向并入 `research/chan`；反向升格只能从最新 `main` 切分支重写提交。`tests/test_retired_references.py` 禁止 `main` 追踪任何 `math_program/` 路径。研究枝条目升格入 `main` 后立即改标 `promoted_to` 并冻结。
3. **三通道隔离与 `AGENTS.md` 作用域豁免**：
   - **第一速（自由数学探索）**：仅限 `research/chan` 内 `math_program/`。探索不设强制工程流程、产出配额或停工节拍。研究工具按需选用。正式采信时按[工程保障](../math-program/ASSURANCE.md)登记和核验证据、独立审查，按实际依赖判定复用与失效。[已有问题与判据](../math-program/QUESTIONS.md)保留原判据，不规定选题顺序。原文溯源、资源、单写与隐私边界始终适用。
   - **第二速（可信数学正本）**：`main` 下的 `formal_math/` 与 `formal_lab/` 只接收语义稳定的命题包升格 PR，须通过声明锁/Comparator 机械保真、传递导入防火墙（Fin 扩展永不升入 `formal_math/`）、唯一一次跨模型家族非作者科学独审及 Shipping。涉及 `.chanlun/definitions/` 教义修订时仍全额适用 `docs/agents/doctrine-rules.md`。
   - **第三通道（工程与实盘）**：任何触碰 `rust/`、`src/newchan/`、Lean↔Rust 镜像、正式回测、实盘资金或凭据的动作自动退出豁免，全额恢复 Wayfinder、CI、Shipping 与两类人工确认门（实盘下单与资金、密钥与凭证）。
4. **承接 ADR 0076–0079 适用范围并冻结 v3.1**：`#2753` 降格为 W5 遗产收尾图后，[ADR 0076](0076-fin-option-replacement-research.md)（Fin）、[ADR 0077](0077-fund-real-fill-research.md)（Fund）、[ADR 0078](0078-named-theorems-research.md)（33 条具名定理）与 [ADR 0079](0079-sector-parity-rotation-research.md)（X 轨板块/合成/跨股）四份已裁研究合同的适用范围正式延展承接至 `research/chan` 内对应研究轨道；v3.1 361 行回写草案作为只读冻结附件连同逐节迁移映射表归档至 `docs/math-program/legacy-v3.1-frozen.md`。
5. **W5 遗产收口范围与台账不可变铁律**：`#2753` 立即停止自动扩票与新研究挂入，不开 5 张新 Wayfinder 轨图；W5 遗产收口只做完 `#2757`（FM-60b）、`#2770`（FM-P0）、`#2756`（M20 在途批次）与 `#2634` 第 31 批 PR（`#2800`）；`#2754`、`#2758` 冻结待 E0 判决；`#2755`、`#2765` 迁入研究枝并带指针收口；保留 `#2732` 与 FM-62 关联义务不遗漏。`formal_lab/ledger.jsonl` 全量 2,411 条台账（2,327 `proved` / 80 `refuted` / 4 `open`）及全部内嵌 `source` 票号**只增不改**，任何关票、降格或迁移均不得删改历史来源记录。

## Considered Options

- **另建独立开发仓库**：被否。研究枝的 Lean 探针需要直接以路径依赖引用 `formal_math/`、`formal_lab/` 的声明锁指纹与 `docs/chanlun/text/blog/` 原文行号；使用同一 Git 历史可以按提交核对输入。主仓公开，私有远端仅备份同一历史的研究枝，不作为第二个开发仓库。
- **把总纲放在 `research/chan` 的 `PROGRAM.md`**：被否。总纲离开 `main` 会重演 v3.1 不在主线树内的失联问题，并制造双正本风险。改由 `main` 持唯一正本 `docs/math-program/MASTER_PLAN.md`，研究枝只持 `PIN.md` 钉选基线提交。
- **按轨新开 5 张 Wayfinder 图替代 `#2753`**：被否。数学探索阶段的问题经常被反例重写或推翻，继续按软件工程图与逐条 PR 推进会重新陷入过程摩擦；改用研究枝内 `blueprint.yaml` 与 `vault/` 管理命题与反例，仅在第二速升格入 `main` 时走 Shipping。

## Consequences

- `main` 的分支保护、`strict: true`、必需检查（`ci-ok`、`DevSkim`）以及 `.agents/playbooks/shipping.md` 中的两类人工确认路径均无任何放松。
- `tests/test_retired_references.py` 在全仓 `test` 与 `formal_math_only` 两条 CI 路径上都会执行 `test_main_forbids_math_program_directory`，机械阻止 `math_program/` 误合入 `main`。
- `docs/math-program/legacy-v3.1-frozen.md` 列入 `tests/test_retired_references.py` 的 `HISTORICAL` 只读历史清单，避免冻结附件中的历史旁支引用误报。总纲、已有问题与判据、工程保障和本 ADR 均接受活文档路径与谱系机械检查。
- 涉及缠论教义修订（修改 `.chanlun/definitions/` 或改变 `formal_math/Chan/Defs/` 公共语义）的决策不受研究枝豁免覆盖，仍须按 `docs/agents/doctrine-rules.md` 完整条文举证与裁定。
