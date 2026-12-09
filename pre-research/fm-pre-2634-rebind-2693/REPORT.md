# PR #2693 非作者重绑定核验报告

重绑定核验：PASS

- PR：https://github.com/Newchanlun/NewChanlun/pull/2693
- 核验评论：https://github.com/Newchanlun/NewChanlun/pull/2693#issuecomment-7537380194
- 原验收评论：https://github.com/Newchanlun/NewChanlun/pull/2693#issuecomment-7537250801
- verifier：gemini-4-neon / medium，Mac 独立进程，非追平作者
- head_sha：`620aabbacf775b91685940280f2e804390a8de30`
- base_sha：`c0247745046a49115e8cd6aee9ac6279c791eead`
- base_branch：`main`
- patch_id：`ce5b3bb8a1e2901974ebd8b17e2c4c35aef2cb20`
- verified_head -> new_head：`bd166f9656cf34aabbc1f5b6b175c501b6a3f9d0` -> `620aabbacf775b91685940280f2e804390a8de30`
- verified_base -> new_base：`e5cc437a8884bdab33d85c76bb1093618b98c27f` -> `c0247745046a49115e8cd6aee9ac6279c791eead`

## 起始磁盘空间（df -h）

### Mac 宿主

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    57Gi    22%    459k  602M    0%   /
/dev/disk3s5         926Gi   824Gi    57Gi    94%     16M  602M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   910Gi    22Gi    98%     13M  226M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux（ubuntu）

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   55G  52% /
mac             932G  910G   22G  98% /Volumes
```

## 阻断清单逐项核验结果

1. 谱系：通过。
   - `git merge-base --is-ancestor` 四对全部返回 0：
     - `verified_base` -> `verified_head`：rc=0
     - `verified_head` -> `new_head`：rc=0
     - `new_base` -> `new_head`：rc=0
     - `verified_base` -> `new_base`：rc=0
   - `git ls-remote origin refs/heads/main` 返回 `c0247745046a49115e8cd6aee9ac6279c791eead`（与 `new_base` 一致，发评前复查仍一致）。
   - 日志：`git_and_ledger.log`。
2. 改动面：通过。
   - `git diff --name-only <new_base> <new_head>` 返回 4 个文件：`formal_lab/ChanLab/Proved/Tower/WiderConfirm.lean`、`formal_lab/ChanLab/Proved/Tower/WiderConfirmCases.lean`、`formal_lab/ChanLabTools/TowerWider.lean`、`formal_lab/ledger.jsonl`。
   - 三个 Lean 文件在 `verified_head` 与 `new_head` 的 blob 完全一致：
     - `WiderConfirm.lean`：`873f7278f6f4c6d80791570bf9531610965d22d9`
     - `WiderConfirmCases.lean`：`b57b46685418399e7f969e5bfa7550dadb25ffe9`
     - `TowerWider.lean`：`d6785dd991765ffe579326c29b6179076ad6dcbb`
   - `git diff <new_base> <new_head> | git patch-id --stable`：`ce5b3bb8a1e2901974ebd8b17e2c4c35aef2cb20`。
3. 台账合并：通过。
   - 脚本：`verify_git_and_ledger.py`（退出码 0）。
   - `verified_base` 271 行，`verified_head` 312 行（新增 41 行，删除 0 行），`new_base` 283 行，`new_head` 324 行。
   - `new_head` 行集合恰为 `new_base` 283 行与 PR 新增 41 行的逐字节并集，无重复行，无重复 `name`，按 `name` 升序排列，以单个换行结尾。
4. 研究库在新头上构建、台账核验与公理检查：通过。
   - 依赖副本：从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 通过 `cp -a` 复制到 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-rebind-2693/packages`，`realpath` 核对通过，未写金源，未重编 Mathlib。
   - 工具链：`scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，`LEAN_NUM_THREADS=4`。
   - `lake build --wfail ChanLab ChanLabTools`：退出码 0，1940 jobs 全部通过（日志 `lake_build.log`）。
   - `python3 -I formal_lab/tools/lab.py admit --check`：退出码 0，输出 `LAB GREEN OK 324`（日志 `lab_admit_check.log`）；台账 SHA-256 前后均为 `28e8ab3f3a6bd527079d530eb1af88b4c452cba521158eb217582f9e22c55892`，`git status --porcelain` 0 行（日志 `git_status_after_admit.log`）。
   - 公理检查（`check_axioms.lean`，日志 `axioms.log`）：退出码 0，两项定理均只依赖 `[propext, Classical.choice, Quot.sound]`：
     - `ChanLab.Tower.widerConfirmedCuts_stable`
     - `ChanLab.Tower.short3_stable_of_localJoinAltAt`
5. 追平未改动 `formal_math` 已有文件：通过。
   - `git diff --name-only --diff-filter=MDRT <verified_base> <new_base> -- formal_math` 退出码 0，输出为空；`--name-status` 仅含 9 个新增（`A`）文件。
6. 新头检查：通过。
   - `gh api "repos/Newchanlun/NewChanlun/commits/620aabbacf775b91685940280f2e804390a8de30/check-runs?per_page=100"` 退出码 0（结果存档 `check_runs.json`），共 49 条 check-runs。
   - `ci-ok`：ID `147973966469`，`status=completed`，`conclusion=success`，`app.id=15368`。
   - `DevSkim`：ID `147972421734`，`status=completed`，`conclusion=success`，`app.id=15368`。

## 观察

- 三个 Lean 文件与已验收版本逐字节一致，台账合并干净，原 `PASS+NOTES` 结论可直接适用于 `new_head`。
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程只读未修改；OrbStack 内临时工作目录 `/var/tmp/fm-pre-2634-rebind-2693` 已在收尾阶段清理。

## 目录产物清单

- `REPORT.md`：本报告
- `pr_comment.md`：PR #2693 评论正文
- `verify_git_and_ledger.py`：谱系、改动面、台账合并与 `formal_math` 变更核对脚本
- `git_and_ledger.log`：脚本运行日志
- `run_lab_checks.sh`：研究库构建、`lab.py admit --check` 与公理检查脚本
- `check_axioms.lean`：公理检查临时 Lean 文件
- `lake_build.log`：`lake build --wfail ChanLab ChanLabTools` 日志
- `lab_admit_check.log`：`lab.py admit --check` 日志
- `git_status_after_admit.log`：`admit --check` 后的工作树状态
- `axioms.log`：`#print axioms` 输出
- `check_runs.json`：`new_head` 的全量 check-runs JSON
