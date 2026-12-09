独立验收：PASS+NOTES
verifier: gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族
head_sha: 93f505412e4b497164d400fd22e9307467ffbbaf
base_sha: adc6be8d8dfab8aeb031241f66b9a53e3ee05165
base_branch: main
patch_id: fcd6e7841383e34e73579bbad941feaff3876c31

1. 越界：通过。`git diff --name-status adc6be8d8dfab8aeb031241f66b9a53e3ee05165 93f505412e4b497164d400fd22e9307467ffbbaf`（退出码 0）与 `gh api repos/Newchanlun/NewChanlun/pulls/2705/files` 均仅列 `.agents/playbooks/shipping.md`、`.github/workflows/formal-lab.yml`、`formal_lab/README.md` 三文件；`gh api repos/Newchanlun/NewChanlun/branches/main/protection` 确认必需检查仍为 `ci-ok` 与 `DevSkim`（`strict: true`），未改 `ci.yml` 与 `formal-math.yml`。
2. 不受信代码进入有权限上下文：通过。`.github/workflows/formal-lab.yml` 仅用 `pull_request`（无 `pull_request_target` 或 `workflow_run`），权限仅 `contents: read`（run `48246346456` 日志第 23 行实证），全文无 `secrets.*`，检出设置 `persist-credentials: false`（日志第 928 行清除 extraheader），前三处缓存用只读 `actions/cache/restore`，`actions/cache/save` 受 `github.event_name != 'pull_request' && github.ref == 'refs/heads/main'` 门控且在本 PR 运行中跳过（step 10 `skipped`）。
3. 作业真正检查研究库：通过。PR 当前头仍为 `93f505412e4b497164d400fd22e9307467ffbbaf`，run `48246346456` 为 `completed/success`；日志显示构建缓存未命中（第 1024 行）后步骤 9 实际冷构建耗时 76 秒并输出 `LAB GREEN OK 324`（第 1126 行，`formal_lab/tools/lab.py:414` 调用 `lake build --wfail ChanLab ChanLabTools` 并捕获 stdout），随后输出 `LAB SELFTEST GREEN 45/45`（第 1185 行）与 `{"selftest":"通过"}`（第 1254 行）；所有检查步骤均设 `set -euo pipefail` 且无 `continue-on-error` 或 `if:`，`lab.py` 在 RED 时返回 1，`sm.py` 在 `require` 失败抛 `ValueError` 时返回 1，步骤 10 的 `always()` 不改变已失败作业的结论。
4. 缓存不能让坏结果变绿：通过。在 OrbStack Lean `v4.36.0` 上独立实测确认，Lake `.trace`（schemaVersion `2025-09-10`）记录源码内容哈希、`leanOptions` 哈希与 `warning` 日志；打包恢复缓存并将源码 mtime 调早至 2020 年后，含 `sorry` 或未用变量的模块仍触发 `Replaying` 并使 `lake build --wfail` 退出 1，修改源码、更改 `lakefile.toml` 选项或删除被导入模块均触发重建或报错退出 1；elan 与 Mathlib 键与 `formal-math.yml` 逐字一致且日志第 955、995 行命中，构建产物键在 `lake exe cache get` 前由步骤 3 一次算定并由恢复与保存共用。
5. 合入规则自洽且未放松：通过。`.agents/playbooks/shipping.md` 差分（+5/-5 行）零改动方向 A 与 B；第 13 行加严要求改动 `formal_lab/` 的 PR 另须同一 head 上 App `15368` 的 `formal-lab` 为 `completed/success`；方向 C 前提句改为说明 `ci-ok` 不构建而 `formal-lab` 构建，累计追平新增排除 `^\.github/workflows/formal-lab\.yml$`，第 5、6 项要求 `new_head` 核验并留痕 `formal-lab`（App `15368`），与第 13 行完全自洽且未放宽任何重验条件。
6. 文档与实现一致：通过。`.github/workflows/formal-lab.yml` 头部注释（第 3-14 行）与 `formal_lab/README.md` 新「CI」一节（第 72-76 行）对运行命令与顺序、UTC 19:17 定时、普通 `pull_request` 无机密、不进受信门、非必需检查、缓存只读复用与仅 `main` 写入、主线 PR 不触发及 `lab.py stale` 处置的描述与工作流实现一致（README 概述触发时机时略去了工作流自身路径与手动触发，见观察）。

## 观察

1. **冷缓存实测耗时与建立热缓存后的提速估计**
   - 本次 run `48246346456`（`fm-elan` 与 `fm-mathlib` 命中，构建产物缓存未命中）总计耗时 562 秒（9 分 22 秒）：Set up job 2s、Checkout 9s、Compute build cache key 1s、Restore elan (~759 MB) 17s、Install elan 0s、Restore Mathlib (~429 MB) 7s、Restore build outputs (miss) 0s、Fetch pinned dependencies (`lake exe cache get`，拉取 9 个仓库 22s + 编译 `cache:exe` 8s + 解压 9116 文件 26s) 58s、`Lab admission check` 76s、`Save build outputs` skipped 0s、`Ledger tool selftest` 166s、`Small-model tool selftest` 222s。
   - 估计 `main` 建立构建产物缓存后，常规研究库 PR 的总耗时将降至约 500 至 520 秒（净节省约 40 至 60 秒，约 8% 至 11%）：步骤 7 恢复约 440 MB 未压缩构建产物会增加约 5 至 15 秒，步骤 9 (`admit --check`) 可从 76 秒降至约 10 至 25 秒；但步骤 8 (`lake exe cache get` 58s) 及耗时大头 `lab.py selftest` (166s) 与 `sm.py selftest` (222s，合计占总时长 69%) 几乎不因此提速，因为 `sm.py selftest` 会将 `ChanLab` 与 `ChanLabTools` 源码复制到隔离目录再完整跑一遍 `admit`（日志第 1242 行 `LAB GREEN OK 334`）。
2. **主线 `formal_math/` PR 不触发、过期靠每日定时发现的取舍**
   - 认同该取舍。研究库单向依赖主线且结论不构成主线依据，主线改动导致研究库编不过属于预期内的「过期」，不应让约 9 分钟的非受信研究库检查反过来挡住主线 PR；每日 UTC 19:17 定时重跑配合 `lab.py stale` 足以将感知延迟控制在 24 小时内，遇到大幅接口重构时也可直接通过已配置的 `workflow_dispatch` 手动触发一次。
3. **可能导致时好时坏的环节**
   - `lake exe cache get` 仍对外部网络与 Actions 10 GB 缓存上限敏感：即便 `fm-mathlib-*` 命中，每次仍要从 GitHub 拉取 9 个依赖仓库（任一仓库限流或断连即失败）；仓库缓存现已在 10 GB 淘汰边缘，新增 `main` 侧 `fm-lab-build-*` 会进一步加剧淘汰压力，一旦 `fm-elan-*` 或 `fm-mathlib-*` 被逐出，本工作流因采用只读恢复无法补写，将连续回退到外部下载。
   - 完整历史检出（`fetch-depth: 0`）本次因 `filter: blob:none` 与稀疏检出仅耗 9 秒，但拉取了全仓 700 多个远端分支引用（日志近 800 行 `* [new branch]`）；随分支和历史膨胀，拉取耗时与偶发网络抖动风险会缓慢上升。
   - 日志第 1266 行出现 Node.js 20 弃用告警（`actions/checkout@v4.2.2`、`actions/cache/restore@v4.2.3`，当前与 `formal-math.yml` 保持同钉选），后续需与主线工作流同步升级。
4. **其他非阻断细节**
   - `lab.py admit --check` 成功时捕获了 `lake build` 标准输出，CI 日志里只能看到耗时与 `LAB GREEN OK 324`，热缓存上线后不易从日志直观确认跳过或重编了哪些模块。
   - `formal_lab/README.md` 新「CI」一节写「触发时机有三种」，省略了 `paths` 中的 `.github/workflows/formal-lab.yml` 自触发以及 `workflow_dispatch` 手动触发；后续可顺手补全。
   - `.agents/playbooks/shipping.md` 第 13 行仅写「改动 `formal_lab/` 的 PR」，未涵盖只改 `.github/workflows/formal-lab.yml` 的 PR；机械重绑定第 5 项粗体小标题仍只写「（及方向 A 形式化门）」（正文已加粗要求方向 C 核对 `formal-lab`），后续可顺手对齐措辞。
   - 构建缓存键的 `SRC` 未纳入 `formal_math/lakefile.toml` 与 `formal_lab/lakefile.toml`：由于 Lake `.trace` 校验 `leanOptions`（已实测确认），这不会导致坏结果变绿，仅在单独修改 `lakefile.toml` 时会使 `main` 侧因精确键命中而跳过刷新缓存，直到下次 `.lean` 变更。
