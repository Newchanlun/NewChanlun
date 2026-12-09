# PR #2706 追平主干后非作者重绑定核验报告

## 结论

重绑定核验：PASS

- verifier: `gemini-4-neon / medium，Mac 独立进程，非追平作者`
- head_sha: `0982cd2b9fbba2175969222a6e086581dfef2d5e`
- base_sha: `1603cfa04e30afed960cab17f53e6468de7b2b9e`
- base_branch: `main`
- patch_id: `8a130ee9e863b3040475b96cead2a3409dca3bce`
- verified_head -> new_head: `3c4ccd2bf01152453e6cf2f9a789ae092a6ba512 -> 0982cd2b9fbba2175969222a6e086581dfef2d5e`
- verified_base -> new_base: `a7d34a231e55075ebb8886ba50d5214f4a81d9f2 -> 1603cfa04e30afed960cab17f53e6468de7b2b9e`
- 原验收结论：https://github.com/Newchanlun/NewChanlun/pull/2706#issuecomment-7546431916

## 磁盘余量记录（核验前）

### macOS 宿主 `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    57Gi    22%    459k  598M    0%   /
/dev/disk3s5         926Gi   824Gi    57Gi    94%     16M  598M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   911Gi    20Gi    98%     14M  213M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux (`ubuntu`) `df -h`

- 准备依赖副本前：`/dev/vdb1` 总计 113G，已用 59G，可用 55G（52%）。
- 复制金源（7.3G）后：`/dev/vdb1` 总计 113G，已用 65G，可用 48G（58%）。

## 环境与隔离

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未写、未 fetch、未建工作树。
- 独立稀疏克隆位于 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-rebind-2706/repo`（`git clone --filter=blob:none --no-checkout`，`git sparse-checkout set formal_math formal_lab scripts`，检出 `0982cd2b9fbba2175969222a6e086581dfef2d5e`）。
- 依赖独占副本位于 `/var/tmp/fm-pre-2634-rebind-2706/repo/formal_math/.lake/packages`，由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 经 `cp -a` 复制，核验 `realpath` 与全树符号链接均不指回金源。
- 工具链按 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` 与 `Lake version 5.0.0-src+611c117`，设置 `LEAN_NUM_THREADS=4`。

## 六项阻断清单逐项核验

1. **谱系**：通过
   - `git merge-base --is-ancestor a7d34a231e55075ebb8886ba50d5214f4a81d9f2 3c4ccd2bf01152453e6cf2f9a789ae092a6ba512` 退出码 `0`
   - `git merge-base --is-ancestor 3c4ccd2bf01152453e6cf2f9a789ae092a6ba512 0982cd2b9fbba2175969222a6e086581dfef2d5e` 退出码 `0`
   - `git merge-base --is-ancestor 1603cfa04e30afed960cab17f53e6468de7b2b9e 0982cd2b9fbba2175969222a6e086581dfef2d5e` 退出码 `0`
   - `git merge-base --is-ancestor a7d34a231e55075ebb8886ba50d5214f4a81d9f2 1603cfa04e30afed960cab17f53e6468de7b2b9e` 退出码 `0`
   - `git ls-remote origin refs/heads/main` 退出码 `0`，返回 `1603cfa04e30afed960cab17f53e6468de7b2b9e`（核验结束前复查仍未前进）
   - 证据日志：`git_checks.log`
2. **改动面与 patch-id**：通过
   - `git diff --name-only 1603cfa04e30afed960cab17f53e6468de7b2b9e 0982cd2b9fbba2175969222a6e086581dfef2d5e`（退出码 `0`）输出恰为 4 个路径：
     - `formal_lab/ChanLab/Proved/Tower/SettledConfirm.lean`
     - `formal_lab/ChanLab/Proved/Tower/SettledConfirmCases.lean`
     - `formal_lab/ChanLabTools/TowerSettled.lean`
     - `formal_lab/ledger.jsonl`
   - `git diff --raw --no-renames --no-abbrev <new_base> <new_head>` 与 `git diff --raw --no-renames --no-abbrev <verified_base> <verified_head>`（退出码均为 `0`）经 `cmp -s` 比对退出码 `0`
   - `git diff 1603cfa04e30afed960cab17f53e6468de7b2b9e 0982cd2b9fbba2175969222a6e086581dfef2d5e | git patch-id --stable`（退出码 `0`）得 `8a130ee9e863b3040475b96cead2a3409dca3bce`
   - 证据日志：`git_checks.log`、`patch_id.log`
3. **追平改了研究库或主线已有 Lean 文件**：通过
   - `git diff --name-only <verified_base> <new_base> -- formal_lab scripts` 退出码 `0`，输出为空
   - `git diff --name-only --diff-filter=MDRT <verified_base> <new_base> -- formal_math` 退出码 `0`，仅输出 `formal_math/README.md`
   - 证据日志：`git_checks.log`
4. **研究库在新头上验证**：通过
   - `cd formal_lab && lake build --wfail ChanLab ChanLabTools` 退出码 `0`（`Build completed successfully (1946 jobs).`）
   - `python3 -I formal_lab/tools/lab.py admit --check` 退出码 `0`，输出 `LAB GREEN OK 363`；`formal_lab/ledger.jsonl` 执行前后 SHA-256 均为 `dbf9530178d489d1a245f010986c147186596fd6f12c8dc48417121cd68fe102`，`git status --short formal_lab/ledger.jsonl` 为空
   - `lake env lean` 查 `#print axioms` 退出码 `0`：
     - `ChanLab.Tower.settled_stable_of_isSettledOrdinary`：`[propext, Classical.choice, Quot.sound]`
     - `ChanLab.Tower.settledConfirmedCuts_stable`：`[propext, Classical.choice, Quot.sound]`
   - 证据日志：`item4_build_admit_axioms.log`
5. **新头检查**：通过
   - `gh api --paginate "repos/Newchanlun/NewChanlun/commits/0982cd2b9fbba2175969222a6e086581dfef2d5e/check-runs?per_page=100"` 退出码 `0`
   - `ci-ok`：ID `148189375537`，`app.id=15368`，`completed/success`（2026-12-09T09:29:30Z）
   - `DevSkim`：ID `148187317917`，`app.id=15368`，`completed/success`（2026-12-09T09:26:35Z）
   - `formal-lab`：ID `148187319449`，`app.id=15368`，`completed/success`（2026-12-09T09:34:13Z）
   - 证据日志：`check_runs.log`
6. **人工确认路径**：通过
   - 按 `new_head:.agents/playbooks/shipping.md` 所列「实盘下单与资金」与「密钥与凭证」全部正则核对 `verified_base..new_base`（67 条路径）与 `new_base..new_head`（4 条路径），Python 脚本退出码 `0`，两类均 0 命中
   - 证据日志：`git_checks.log`

## 观察

- `verified_base..new_base` 区间对 `formal_math/` 新增 6 个 Lean 文件并修改 `formal_math/README.md`，与任务书背景完全一致。
- 本轮构建复用预编译依赖副本，全程未触发 Mathlib 源码编译，也未触碰金源与受保护路径。
- 网络交互中对 GitHub 的 promisor lazy-fetch 与 `gh api` 各出现一次偶发 TLS/EOF 抖动，重试后正常完成。

## 产物清单

- `01_setup_repo.sh`
- `02_git_checks.sh`
- `03_prepare_packages.sh`
- `04_build_and_verify.sh`
- `05_check_runs.sh`
- `git_checks.log`
- `patch_id.log`
- `prepare_packages.log`
- `item4_build_admit_axioms.log`
- `check_runs.log`
- `pr_comment.md`
- `REPORT.md`
