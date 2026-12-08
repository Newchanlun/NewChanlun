# PR #2665 并入主干后的非作者重绑定核验报告

- 结论：`重绑定核验：PASS`
- PR 评论：https://github.com/Newchanlun/NewChanlun/pull/2665#issuecomment-7525357952
- 第三轮已验收评论：https://github.com/Newchanlun/NewChanlun/pull/2665#issuecomment-7524929078
- verifier：`gemini-4-neon / medium，Mac 独立进程，非作者`
- `head_sha`：`6791ac5798a6eeb72720beafa5fb1c03445d801e`
- `base_sha`：`fab255327932ae0df0fc1a72d2d60ed19b86da2b`
- `base_branch`：`main`
- `patch_id`：`4c5a8bf73c202d5f238bb37719f82dd65a752d02`
- `verified_head -> new_head`：`1c3c711ff5284e4aac03405b0d32e914f3c51709 -> 6791ac5798a6eeb72720beafa5fb1c03445d801e`
- `verified_base -> new_base`：`c5bd33b8445ed64567cadea0ccde83326f3b290a -> fab255327932ae0df0fc1a72d2d60ed19b86da2b`

## 起始磁盘状态

### macOS (`df -h`)

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    58Gi    22%    459k  609M    0%   /
/dev/disk3s5         926Gi   823Gi    58Gi    94%     16M  609M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   906Gi    25Gi    98%     13M  265M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux (`orb run df -h`)

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   59G   56G  52% /
tmpfs            13G  4.0K   13G   1% /tmp
```

## 环境与隔离

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作、未执行 `git fetch` 或新建工作树。
- 在 OrbStack Linux `/var/tmp/fm-pre-2634-rebind-2665/repo` 执行无 blob 稀疏克隆（`formal_math formal_lab scripts`），检出 `6791ac5798a6eeb72720beafa5fb1c03445d801e`。
- 从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 使用 `cp -a` 派生独占副本至 `/var/tmp/fm-pre-2634-rebind-2665/repo/formal_math/.lake/packages`，经 `realpath` 核对无指回金源的符号链接。
- 通过 `source scripts/fm_env.sh` 定位 Lean 4.36.0 工具链，全程设置 `LEAN_NUM_THREADS=4`，未并行执行多个 `lake build`，未触碰 `formal/`、金源及受保护缓存目录。

## 六项阻断清单核验结果

1. 谱系：通过。`check_item1_2.sh` 核验四对 `git merge-base --is-ancestor` 均退出 0；`git ls-remote origin refs/heads/main` 退出 0 且为 `fab255327932ae0df0fc1a72d2d60ed19b86da2b`（发评论前复查未变）；`git diff new_base new_head | git patch-id --stable` 为 `4c5a8bf73c202d5f238bb37719f82dd65a752d02`。
2. 代码被动过：通过。`git rev-parse <verified_head>:formal_lab/tools` 与 `<new_head>:formal_lab/tools` 均为 `730fd7775ae4e5b92b81e8becf054983a92df45d`；`git diff --quiet verified_head new_head -- formal_lab/README.md` 退出 0；`git diff --quiet new_base new_head -- formal_lab/ChanLab formal_lab/ChanLabTools` 退出 0。
3. 台账合并：通过。`python3 -I check_ledger.py` 退出 0（176 行集合等于 `new_base`，176 行手填字段逐字节相同，原有 142 行全部字段含 `base_commit` 与 `verified_head` 逐字节相同，34 行 `Tower` 条目齐全，按 `name` 排序、键序与编码规范）；在 `new_head` 上运行 `python3 -I formal_lab/tools/lab.py admit` 退出 0 且 `git diff --quiet -- formal_lab/ledger.jsonl` 退出 0。
4. 入库检查：通过。`python3 -I formal_lab/tools/lab.py admit --check` 输出 `LAB GREEN OK 176`（退出 0）且 `git status --porcelain -- formal_lab/ledger.jsonl` 为空；`python3 -I formal_lab/tools/lab.py selftest` 输出 `LAB SELFTEST GREEN 45/45`（退出 0）。
5. 新禁用与 #2671 文件：通过。`admit --check` 为绿；逐行审阅 `formal_lab/ChanLab/Proved/Tower/Cases.lean`（94 行）、`Evaluator.lean`（250 行）、`Invariance.lean`（283 行），均以 `module` 开头、无 `meta import`、仅含常规定义、定理与标准战术（`Cases.lean` 使用内核归约 `decide +kernel`），未出现本 PR 禁用清单中的写法。
6. 连累主线：通过。首次 `cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail` 退出 0（3966 jobs，耗时 1m46s）；完成前述各项后第二次执行同一命令，退出 0（3966 jobs），仅回放 `Chan.Smoke` 既有 `#check` 信息，无任何 `Chan` 模块被重编；`git status --porcelain -- formal_math/` 退出 0 且输出为空。

## 观察

- 原有 142 行在 `verified_head` 与 `new_head` 之间全部字段（含 `base_commit`）逐字节一致，0 处差异。
- 新增 34 行 `Tower` 条目在 `new_base` 与 `new_head` 之间全部字段逐字节一致，0 处差异。
- `git diff --name-status verified_head new_head` 仅包含 #2671 新增的 4 个 Lean 文件与 `formal_lab/ledger.jsonl`。

## 留档清单

- `check_item1_2.sh`、`item1_2.log`：谱系与代码差异核验脚本及日志。
- `check_ledger.py`、`check_ledger_static.log`、`diff_tower_fields.py`：台账静态核对脚本、日志与 Tower 字段比对脚本。
- `run_fm_build.sh`、`formal_math_build_1.log`、`formal_math_build_2.log`：主线首次与二次构建脚本及日志。
- `run_lab_checks.sh`、`lab_checks.log`：研究库 `admit --check`、`admit` 重算比对与 `selftest` 脚本及日志。
- `pr_comment.md`：发布到 PR #2665 的评论正文。

## 收尾清理

- 已删除 OrbStack 临时工作目录 `/var/tmp/fm-pre-2634-rebind-2665`。
- 已执行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-2634-rebind-2665"` 同步镜像。
