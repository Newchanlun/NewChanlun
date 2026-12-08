# PR #2684 非作者独立验收报告

- 结论：`独立验收：PASS+NOTES`
- PR 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2684#issuecomment-7531686351
- `verifier`：gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族
- 受审 PR：https://github.com/Newchanlun/NewChanlun/pull/2684
- 关联 Issue：https://github.com/Newchanlun/NewChanlun/issues/2661
- `base_branch`：`main`
- `base_sha`：`85116cdac6f24c2e9e1516e1834097f9758e5dbf`
- `head_sha`：`95e822985f24bf5969ac9bde5919f8d8dc4ace3b`（开工与复核时 PR 头均为此提交）
- `patch_id`：`13cf71fc7309d4925c15a0f41141127cdbbc35d3`（自算 `git diff 85116cdac6f24c2e9e1516e1834097f9758e5dbf 95e822985f24bf5969ac9bde5919f8d8dc4ace3b | git patch-id --stable`，与作者侧一致）

## 环境与磁盘读数（`df -h`）

Mac 宿主 `df -h`：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    50Gi    24%    459k  525M    0%   /
/dev/disk3s5         926Gi   831Gi    50Gi    95%     16M  525M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   907Gi    24Gi    98%     13M  249M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    65Gi    47Gi    58%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`，arm64）`df -h /var/tmp`：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   66G   48G  58% /
```

独立工作目录：OrbStack Linux `/var/tmp/fm-pre-2661-verify-2684/repo`（无 blob 克隆 `git clone --filter=blob:none https://github.com/Newchanlun/NewChanlun.git`，带完整提交历史；未触碰 `/Users/silencehan/Projects/NewChanlun`；未运行 `lake`、`cargo`、`rustc`）。

## 五项封闭阻断清单核验结果

1. **越界：未命中**
   - `git diff --raw --no-renames --no-abbrev 85116cdac6f24c2e9e1516e1834097f9758e5dbf 95e822985f24bf5969ac9bde5919f8d8dc4ace3b` 仅输出一条 `M .agents/playbooks/shipping.md`（`100644 -> 100644`）。
   - 逐行对照 `pr-2684.diff`（+8/-4 行）：仅在第 17 行引言括号补充方向 C 来源说明、第 19 行列表补「方向 C」、第 26 至 28 行新增方向 C 条文、第 34 行补第 2 项方向 C 附加核验、第 37 行第 5 项补「方向 B、C 不要求 `formal-math-pr`；」、第 38 行第 6 项补方向 C 留痕项。方向 A、方向 B 原文及必需检查、`strict`、分支保护、`--admin`、高风险路径与合入命令文字均零改动。

2. **放宽：未命中**
   - 研究库构建与入库检查路径核查：`formal_lab/lakefile.toml` 与 `lake-manifest.json` 仅指向 `../formal_math` 与 `../formal_math/.lake/packages`；通读 `formal_lab/tools/lab.py`（837 行）、`sm.py`（1444 行）、`sm_mine.py`（519 行）、`Audit.lean`、`DropRun.lean` 与 `ChanLabTools/*.lean`，研究库工具仅读取 `formal_lab/`、`formal_math/`（含 `statement-lock.json` 与 `.lean` 文件）以及 Git 历史。
   - `base_commit` 与 Git 历史分析：`lab.py:379-396,431-447` 中，`admit --check` 在全部非 `base_commit` 现算字段不变且台账已有 `base_commit` 是 `HEAD` 的祖先时保留原 `base_commit`。方向 C 第 2 项强制 `git merge-base --is-ancestor "$verified_head" "$new_head"` 退出 `0`（合并式追平），由传递性保证 `verified_head` 上合法的台账 `base_commit` 在 `new_head` 上必仍为祖先；同时强制 `new_head` 与 `verified_head` 的 `formal_lab`、`formal_math` 两棵树对象 ID 分别相等，故所有现算字段不变，`admit --check` 与 `selftest` 结果不可能被追平改变。即使累计追平中曾对 `formal_math/` 改后再回滚，`same and known_base(kept)` 仍为真，`admit --check` 保持原值不变，`selftest` 中 `current^` 亦有效。
   - 根目录与 `.github/` 影响核查：追平侧排除全部不含 `/` 的根目录文件（含 `.gitattributes`、`.gitignore`、`.gitmodules`、`pyproject.toml`、`uv.lock`、`AGENTS.md`）、`scripts/`（含 `scripts/fm_env.sh` 与 `scripts/devskim_*`）、`tests/`、`s_session/tests/`、DevSkim 相关文件与 `formal-math.yml`，且触及 `ci.yml` 时强制验证双端 `100644` 及非 `jobs` 顶层字段与 `jobs.changes`、`jobs.test`、`jobs.ci-ok` 完全一致。`new_head` 上还必须重新通过由 App `15368` 运行的 `ci-ok` 与 `DevSkim`。
   - 主线形式化门核查：对照 `formal_math/verification/precheck/precheck.py:17-27,2136-2188,2311-2326`，本 PR 侧只允许精确小写 `^formal_lab/` 或 `^\.github/devskim-reviewed-1488\.json$` 且须普通文件，追平侧按 ASCII 忽略大小写排除 `^formal_math(/|$)`、`^scripts(/|$)`、`^\.github/workflows/formal-math\.yml$` 并拦截 `.github` 与 `.github/workflows` 的大小写变体（覆盖 `MANAGED_CASE` 全部 6 键），不会改变 `formal-math-pr` 的受管改动集合与判定。
   - 大小写变体、改名、删除与软链核查：两侧均以 `git diff --raw -z --no-renames --no-abbrev` 枚举，改名拆为删旧增新两端均受检；本 PR 侧禁用 `120000` 软链与 `160000` gitlink，且构建配置按 ASCII 忽略大小写匹配；追平侧在非排除目录新增软链不影响研究库构建、`lab.py` 或 `precheck.py`（且 `devskim.yml` 会在 `new_head` 重跑时检测指向改动目标的软链）。

3. **漏排除：未命中**
   - 经全量检索 `formal_lab/` 下全部配置、Lean 源码与 Python 脚本，研究库及其工具会读取的仓内路径仅限于 `formal_lab/`、`formal_math/`（含其配置与 `statement-lock.json`）、以及入口前提 `scripts/fm_env.sh`（属 `^scripts(/|$)`）。上述路径及其大小写变体均已被方向 C 追平侧排除清单覆盖；未发现任何位于排除清单之外且可改变构建、`admit --check`、`selftest` 或主线形式化门判定的仓内路径。

4. **回放不一致：未命中**
   - 使用独立脚本 `replay_direction_c.py` 对 7 张 PR 的全部 8 次 `重绑定核验：` 追平逐条核验方向 C 全部条件（路径与模式、零交集、四条祖先关系、最终树 `--raw -z` 逐字节恒等、`patch-id`、`formal_lab` 与 `formal_math` 树对象 ID、触及 `ci.yml` 时的 YAML 三作业契约比对、高风险路径，以及经 `gh api` 实查当时 `new_head` 上的 `ci-ok` 与 `DevSkim` App `15368` 通过记录与当时 `origin/main` 核对记录）。
   - 关于 #2641 次数说明：#2661 票面写 #2641 追平过两次。查实提交历史中 #2641 确有两次合并 `origin/main`（`4775b43c6a3d` 在第一轮独立验收 `BLOCK` 前；`269ce23235c4` 在第二轮独立验收 `PASS` 之后），但 `重绑定核验：` 评论仅 1 条（#issuecomment-7506753102，对应 `c22fc98188 -> 269ce23235`）。
   - 8 次回放结果：3 次命中方向 C（#2641、#2644、#2663），当时非作者核验结论依次为 `PASS+NOTES`、`PASS+NOTES`、`PASS`，均无真实问题；5 次不命中方向 C（#2654 第 1 次、#2654 第 2 次、#2665、#2671、#2681），均被方向 C 准确拦截。零误放行，全部一致。

5. **自相矛盾：未命中**
   - 逐项核对第 1 至 6 项及方向 C 条文：第 1 项白名单与排除清单、第 2 项四条祖先关系与两组树对象 ID、第 3 项高风险路径、第 4 项追平 `origin/main`、第 5 项必需检查（方向 B、C 不要求 `formal-math-pr`）、第 6 项留痕清单（方向 C 的 `ci.yml` 三作业契约比对、本 PR 侧 `devskim-reviewed-1488.json` 语义差分、两组树对象 ID、`ci-ok` 与 `DevSkim` check-run ID）一一对应，主控可按条文直接执行。

## 既往追平回放表

说明：第 4 项（追平远端主干）按当时各条 `重绑定核验：` 评论中实录的 `git ls-remote origin refs/heads/main` 读数核对，8 次均等于各自 `new_base`；第 5 项经 `gh api` 查实，8 次追平的 `new_head` 上 `ci-ok` 与 `DevSkim` 均存在、`app.id == 15368` 且为 `completed/success`。

| PR | `verified_head -> new_head` | 方向 C 判定 | 不命中时的理由 | 当时核验结论 | 是否一致 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| #2641（仅找到 1 次重绑定核验；另 1 次追平 `4775b43c6a` 在首轮验收前） | `c22fc9818889 -> 269ce23235c4` | 命中 | 无（追平仅改 `ci.yml`，YAML 三作业契约完全一致；两棵树 ID 相等；`ci-ok` `147228177040`、`DevSkim` `147226248886` 通过） | `PASS+NOTES` | 一致 |
| #2644 | `78bd371bd4e9 -> 8dde87bbca74` | 命中 | 无（追平改 `ci.yml` 与 7 个 `rust/` 文件，YAML 三作业契约完全一致；两棵树 ID 相等；`ci-ok` `147289788718`、`DevSkim` `147288056596` 通过） | `PASS+NOTES` | 一致 |
| #2654（第 1 次） | `142e215f5c1d -> 830a08c6f89e` | 不命中 | 追平侧命中 `^formal_lab(/\|$)`（7 条 `formal_lab/` 路径）；`formal_lab` 树对象 ID 改变（`ed3ccf47dc -> 0a3b6e9a2b`） | `PASS+NOTES` | 一致 |
| #2654（第 2 次） | `142e215f5c1d -> a678c5b9e3a9` | 不命中 | 累计追平 `verified_base..new_base` 仍含第 1 次引入的 7 条 `formal_lab/` 路径；`formal_lab` 树对象 ID 改变（`ed3ccf47dc -> 0a3b6e9a2b`） | `PASS+NOTES` | 一致 |
| #2663 | `6843702b8e7f -> 26292422fe78` | 命中 | 无（追平改 2 个 `.github/scripts/*.tsv` 与 `ci.yml`，YAML 三作业契约完全一致；两棵树 ID 相等；`ci-ok` `147530150377`、`DevSkim` `147527625561` 通过） | `PASS` | 一致 |
| #2665 | `1c3c711ff528 -> 6791ac5798a6` | 不命中 | 两侧在 `formal_lab/ledger.jsonl` 有交集；追平侧含 5 条 `formal_lab/` 路径；最终树 `--raw -z` 不等；`patch-id` 改变（`3673763a8d -> 4c5a8bf73c`）；`formal_lab` 树 ID 改变 | `PASS` | 一致 |
| #2671 | `b71e8e085ccf -> 427d01c8ba32` | 不命中 | 追平侧触及 `ci.yml` 且 YAML 解析后 `jobs.ci-ok` 定义变化（`needs` 与 `steps` 新增拆分作业 `rust-test-default-theta-o1`、`rust-test-default-coverage`），未通过三作业契约比对 | `PASS+NOTES` | 一致 |
| #2681 | `da90b7972d1f -> fdb3cdfc7a69` | 不命中 | 两侧在 `formal_lab/ledger.jsonl` 有交集；追平侧含 4 条 `formal_lab/` 路径；最终树 `--raw -z` 不等；`patch-id` 改变（`cd78766596 -> a7a7bed052`）；`formal_lab` 树 ID 改变 | `PASS` | 一致 |

## 观察

1. **若将来研究库新增 CI 作业（#2633 计划中），方向 C 文字需要同步修改**：
   - 前提说明（第 26 行）写明「现行 CI 也不构建它……不依赖 `ci-ok` 对研究库的覆盖」，接入 CI 后该前提将过时，需同步更新。
   - 追平侧排除与 `ci.yml` 契约比对（第 28 行）：若新建独立工作流（如 `.github/workflows/formal-lab.yml`）或新增门脚本，须将其加入追平侧排除清单（与 `formal-math.yml` 同级）；若在 `ci.yml` 内增设研究库作业或调整 `SKIP_RE`，仅比对 `jobs.changes`、`jobs.test`、`jobs.ci-ok` 三作业可能覆盖不到新增的研究库作业定义本身，需将新作业纳入契约比对或改为触及即排除。
   - 第 5 项与第 6 项（第 37 至 38 行）：若新增独立研究库检查作为准入门，第 5 项须改为要求方向 C 在 `new_head` 上核验该检查由 App `15368` `completed/success` 通过，第 6 项须同步要求实录其 check-run ID。建议在引入研究库 CI 作业的同一张 PR（或配套前置 PR）里修改 `shipping.md`。
2. **#2671 完整回放结果与 PR 正文初步路径筛查的差异**：PR #2684 正文注明作者仅做了路径筛查并将 `ci.yml` 三作业契约比对留给独审，因此正文将 #2671 列入路径命中。本轮完整执行 YAML 比对后，#2671 因追平改动了 `jobs.ci-ok` 的 `needs` 与 `steps` 而被方向 C 拦截（不命中），体现三作业契约比对生效、保守退回非作者重验。
3. **总则与方向 C 祖先要求的措辞微调空间**：第 17 行引言保留了「不对中间追平历史形态作过程性承诺」，而方向 C 第 26 行与第 34 行要求合并式追平（`verified_head` 是 `new_head` 的祖先）。执行上无歧义（方向 C 是更严格的特化，rebase 追平自动不命中并转常规重验），后续顺手修订时可在第 17 行补「除方向 C 另有祖先要求外」令行文更一致。
4. **工具代码读取外部路径的隐含前提**：方向 C 本 PR 侧排除了 5 个研究库构建配置，但允许改动 `formal_lab/tools/` 与 `ChanLabTools/`（这是覆盖 #2641、#2644 等工具 PR 所必需的）。现役代码已核实只读 `formal_lab/`、`formal_math/` 与 Git 历史；若未来有 PR 让 `formal_lab/tools/` 读取仓内第三处路径（例如 `docs/` 或 `rust/`），则「只读两棵树」的前提不再成立，需同步扩充追平侧排除清单。
5. **`.github/devskim-reviewed-1488.json` 语义差分的细微差异**：方向 C 要求该文件内变动条目的 `path` 匹配规范小写 `^formal_lab/`，未像方向 B 那样再排除构建配置路径（如 `formal_lab/lake-manifest.json`）。由于 `DevSkim` 在 `new_head` 上重跑且两棵树未变，不构成放宽，仅作记录。

## 归档清单

目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2661-verify-2684/` 包含：
- `REPORT.md`：本报告
- `pr-comment.md`：发表于 PR #2684 的评论全文
- `replay_direction_c.py`：方向 C 完整回放脚本
- `fetch_check_runs.py`、`check_runs.json`、`fetch_check_runs.log`：8 次历史追平 `new_head` 的 check-runs 实查脚本与结果
- `replay_results.json`：8 次历史追平逐项核验原始输出
- `extract_pr_comments.py`、`pr-comments-summary.txt`：7 张历史 PR 评论提取脚本与摘要
- `pr-2684.diff`、`shipping-base.md`、`shipping-head.md`：受审差分与基线/头部全文
- `pr-2641.json`、`pr-2644.json`、`pr-2654.json`、`pr-2663.json`、`pr-2665.json`、`pr-2671.json`、`pr-2681.json`、`issue-2545.json`、`issue-2633.json`：相关 PR/Issue 原始元数据
- `lab.py.txt`、`sm.py.txt`、`sm_mine.py.txt`、`ci.yml.txt`、`precheck.py.txt`、`run_pr_gate.sh.txt`：用于静态依赖审计的冻结基线源码副本
