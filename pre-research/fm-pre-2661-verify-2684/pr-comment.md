独立验收：PASS+NOTES
verifier: gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族
head_sha: 95e822985f24bf5969ac9bde5919f8d8dc4ace3b
base_sha: 85116cdac6f24c2e9e1516e1834097f9758e5dbf
base_branch: main
patch_id: 13cf71fc7309d4925c15a0f41141127cdbbc35d3

1. 越界：未命中；`git diff --raw --no-renames --no-abbrev` 仅含 `.agents/playbooks/shipping.md`，逐行核对未改动方向 A、B 原文及必需检查、`strict`、分支保护、`--admin` 相关文字（仅在共用第 1、2、5、6 项及引言来源括号增补方向 C 内容）。
2. 放宽：未命中；核对 `formal_lab/lakefile.toml`、`lake-manifest.json`、`tools/{lab.py,sm.py,sm_mine.py,Audit.lean,DropRun.lean}`、`ChanLabTools/`、`.github/workflows/{ci,formal-math,devskim}.yml` 与 `precheck.py`，在方向 C 合并式追平（`verified_head` 是 `new_head` 祖先）、两棵树对象 ID 恒等、本 PR 侧禁软链/gitlink 与构建配置、追平侧排除清单及 `ci.yml` 三作业契约比对加新头 `ci-ok`/`DevSkim` 重跑约束下，未构造出可改变研究库构建、`admit --check`、`selftest` 或主线形式化门判定的追平。
3. 漏排除：未命中；研究库及其工具读取的仓内路径仅限 `formal_lab/`、`formal_math/`（含 `statement-lock.json` 与依赖配置）及入口前提 `scripts/fm_env.sh`（属 `^scripts(/|$)`），连同大小写变体均已被方向 C 追平侧排除清单覆盖。
4. 回放不一致：未命中；用 `replay_direction_c.py` 逐条回放 7 张 PR 共 8 次 `重绑定核验：` 追平（#2641 实查仅 1 条重绑定核验评论，另 1 次追平 `4775b43c6a` 发生在首轮验收 BLOCK 前），方向 C 命中 3 次（#2641、#2644、#2663，当时均为 `PASS` 或 `PASS+NOTES` 且无真实问题）、不命中 5 次（#2654 两次、#2665、#2671、#2681），零误放行且全部一致。
5. 自相矛盾：未命中；方向 C 条文与第 1 至 6 项（含四条祖先关系、两组树对象 ID、方向 B/C 不要求 `formal-math-pr` 及第 6 项留痕要求）一一对应，主控可按文字直接执行。

## 回放表

第 4 项按当时各条 `重绑定核验：` 评论实录的 `origin/main` 读数核对（8 次均等于 `new_base`）；第 5 项经 `gh api` 查实 8 次 `new_head` 上 `ci-ok` 与 `DevSkim` 均存在、`app.id == 15368` 且 `completed/success`。

| PR | `verified_head -> new_head` | 方向 C 判定 | 不命中时的理由 | 当时核验结论 | 是否一致 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| #2641（仅找到 1 次重绑定核验；另 1 次追平 `4775b43c6a` 在首轮验收前） | `c22fc9818889 -> 269ce23235c4` | 命中 | 无 | `PASS+NOTES` | 一致 |
| #2644 | `78bd371bd4e9 -> 8dde87bbca74` | 命中 | 无 | `PASS+NOTES` | 一致 |
| #2654（第 1 次） | `142e215f5c1d -> 830a08c6f89e` | 不命中 | 追平侧命中 `^formal_lab(/\|$)`（7 条路径）；`formal_lab` 树 ID 变化 | `PASS+NOTES` | 一致 |
| #2654（第 2 次） | `142e215f5c1d -> a678c5b9e3a9` | 不命中 | 累计追平 `verified_base..new_base` 仍含 7 条 `formal_lab/` 路径；`formal_lab` 树 ID 变化 | `PASS+NOTES` | 一致 |
| #2663 | `6843702b8e7f -> 26292422fe78` | 命中 | 无 | `PASS` | 一致 |
| #2665 | `1c3c711ff528 -> 6791ac5798a6` | 不命中 | `formal_lab/ledger.jsonl` 有交集；追平侧含 5 条 `formal_lab/` 路径；`--raw -z` 不等；`patch-id` 与 `formal_lab` 树 ID 均变化 | `PASS` | 一致 |
| #2671 | `b71e8e085ccf -> 427d01c8ba32` | 不命中 | 追平侧触及 `ci.yml` 且 YAML 解析后 `jobs.ci-ok` 定义变化（`needs` 与 `steps` 新增 `rust-test-default-theta-o1`、`rust-test-default-coverage`），未过三作业契约比对 | `PASS+NOTES` | 一致 |
| #2681 | `da90b7972d1f -> fdb3cdfc7a69` | 不命中 | `formal_lab/ledger.jsonl` 有交集；追平侧含 4 条 `formal_lab/` 路径；`--raw -z` 不等；`patch-id` 与 `formal_lab` 树 ID 均变化 | `PASS` | 一致 |

## 观察

- **若将来研究库新增 CI 作业（#2633 计划中），方向 C 文字需要改**：(1) 第 26 行前提中「现行 CI 也不构建它……不依赖 `ci-ok` 对研究库的覆盖」会过时；(2) 若新增独立工作流（如 `.github/workflows/formal-lab.yml`）或门脚本，须加入追平侧排除清单；若并入 `ci.yml`，当前仅比对 `jobs.changes`、`jobs.test`、`jobs.ci-ok` 三作业可能覆盖不到新增的研究库作业定义本身，需同步扩展比对或排除范围；(3) 若研究库 CI 作业成为独立准入门，第 5 项须要求方向 C 核验该检查由 App `15368` 通过，第 6 项须同步实录其 check-run ID。建议与新增研究库 CI 作业的 PR 同步修改 `shipping.md`。
- **#2671 回放与 PR 正文初步路径筛查的差异**：PR 正文只核路径并把 `ci.yml` 契约比对留给独审，故将 #2671 归为路径命中；完整执行 YAML 三作业契约比对后，#2671 因 `jobs.ci-ok` 的 `needs` 与 `steps` 有变动而不命中方向 C，被保守退回非作者重验。
- **总则与方向 C 祖先条件的措辞微调空间**：第 17 行引言保留「不对中间追平历史形态作过程性承诺」，而方向 C 要求合并式追平（`verified_head` 是 `new_head` 祖先）。执行上无歧义（rebase 追平自动不命中方向 C），后续可顺手在第 17 行补「除方向 C 另有祖先要求外」。
- **工具不读仓内第三处路径的隐含前提**：方向 C 允许本 PR 改动 `formal_lab/tools/` 与 `ChanLabTools/`（覆盖 #2641、#2644 等工具 PR），当前代码确只读 `formal_lab/`、`formal_math/` 与 Git 历史；若未来有 PR 让研究库工具读取仓内其他目录，需同步将该目录加入追平侧排除清单。
- **`.github/devskim-reviewed-1488.json` 条目范围**：方向 C 语义差分仅限定变动条目的 `path` 匹配 `^formal_lab/`，未排除研究库 5 个构建配置文件的条目（与方向 B 略有差异）；因 `DevSkim` 在 `new_head` 重跑且两棵树未变，不构成放宽。

开工与发评论前 PR #2684 头均与冻结 `head_sha` 一致。完整报告、回放脚本与日志归档于 `fm-pre-2661-verify-2684`。
