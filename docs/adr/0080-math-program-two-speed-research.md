# ADR 0080：采用双速数学研究范式并登记 research/chan 长期推论容器枝

> 正本：本文件裁定 NewChanlun 新数学研究总计划的分支名分、三通道隔离边界、ADR 0076–0079 适用范围承接与 W5 遗产切割规则；不改交易规则、实盘通道或生产参数。
> 最后裁定：[#2815](https://github.com/Newchanlun/NewChanlun/issues/2815)（2026-12-12，仅修订第 2 项的研究组织方式）。原裁定 `#2801`（2026-12-11，基线 `origin/main@c5f22be38e`）。
> 受影响代码清单：本次只改本 ADR 与 [总纲](../math-program/MASTER_PLAN.md)，无代码变更。`#2801` 涉及 `AGENTS.md`（`## 派发与开工纪律` 增补单句作用域豁免）、`docs/math-program/MASTER_PLAN.md`、`docs/math-program/legacy-v3.1-frozen.md`、`tests/test_retired_references.py`（新增 `HISTORICAL` 条目与 `main` 禁入 `math_program/` 机械守卫）；不改动 `formal_math/`、`formal_lab/` 或 `rust/` 代码。

## 决策背景

原图 `#2753` 同时混装 W5 主线收口、四条已裁并行研究轨与小模型出题环，并以软件工程的 Issue / PR 瀑布驱动数学探索；同时，其依赖的 v3.1 总计划草案不在 `main` 树内，违反 [ADR 0004](0004-generation-constitution.md)「`main` 为唯一现役线与单源入口」的纪律。经四轮跨模型数学对撞与 Lean 4.36.0 实证，核心结构问题（一类点可达性与选锚时钟、序锥图册表示、来源条码闭包、多重赋格整数流与折叠拓扑）需要允许竞争定义、快速反例证伪与 Statement-first 探索的独立研究环境，而可信数学正本与生产代码必须继续保持零妥协的审查与 CI 防线。

## 裁定内容

1. **修订 ADR 0004「现役线与工位」**：在保留 [ADR 0004](0004-generation-constitution.md) 第 47–48 行「`main` 是唯一现役本地线、远端默认分支与自动化基线」的前提下，新增登记 **`research/chan`** 为同仓独立**长期推论容器枝**。该枝不是第二条现役线，不承担 CI、发布或 ancestry 判据；其内容属 [ADR 0012](0012-inference-layer-document-naming.md) 推论层，不得直接引作教义或 ADR 依据。`research/chan` 相对 `main` 仅允许写入 `math_program/` 目录，仅在本地开发，**永不整枝合入 `main`**。唯一推送目标是经核实为私有的备份远端 `research-backup`（`Newchanlun/NewChanlun-research-backup`），严禁推送至公开主仓 `Newchanlun/NewChanlun`。只读快照经 Tailscale 私网用增量 `git bundle` 分发。
2. **确立唯一总纲正本与防双正本五锁**：新数学研究总计划的唯一正本固定为 `docs/math-program/MASTER_PLAN.md`（位于 `main`），以事件与依赖驱动，不设人造日历排期或重型调用周预算硬上限。唯一主控依总纲 §2.2 自主选择研究方法，允许授权范围内递归分工。脚本穷举是可选的探索方法，不是启动证明的前置条件。重型调度和可信核验权不随分工下放，资源限制、反例约束与独立审查不变。研究枝仅通过 `PIN.md` 钉选 `baseMain` 与总纲提交号，禁止另立总纲；`main` 定期单向并入 `research/chan`，反向升格只能从最新 `main` 切分支重写提交；`tests/test_retired_references.py` 机械禁止 `main` 追踪任何 `math_program/` 路径；研究枝条目升格入 `main` 后立即改标 `promoted_to` 墓碑冻结。
3. **三通道隔离与 `AGENTS.md` 作用域豁免**：
   - **第一速（自由数学探索）**：仅限于 `research/chan` 内 `math_program/`，在 `AGENTS.md` 中获单句作用域豁免，以版本化命题、反例探针与复现回执代替先挂票、Wayfinder / pstack 与逐发 PR。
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
- `docs/math-program/legacy-v3.1-frozen.md` 列入 `tests/test_retired_references.py` 的 `HISTORICAL` 只读历史清单，避免冻结附件中的历史旁支引用误报，同时保证 `MASTER_PLAN.md` 与本 ADR 均接受活文档路径与谱系机械检查。
- 涉及缠论教义修订（修改 `.chanlun/definitions/` 或改变 `formal_math/Chan/Defs/` 公共语义）的决策不受研究枝豁免覆盖，仍须按 `docs/agents/doctrine-rules.md` 完整条文举证与裁定。
