# PR #2716 追平主干后的非作者重绑定核验报告

- 结论：`重绑定核验：PASS`
- 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2716#issuecomment-7552391765
- 原独审链接：https://github.com/Newchanlun/NewChanlun/pull/2716#issuecomment-7552225025
- verifier：gemini-4-neon / medium，Mac 独立进程，非追平作者
- head_sha：`5d057a14428273567a6140b100aaafc9af20f4db`
- base_sha：`42ce24275267a4056dff5a648b9cfa6478f0a96e`
- base_branch：`main`
- patch_id：`631f5814c3ff22b9901bd6dac2fdb6ac8fed5a41`
- verified_head -> new_head：`95bcb39a424c9ef574b3178c9b4e1a4d6610737d` -> `5d057a14428273567a6140b100aaafc9af20f4db`
- verified_base -> new_base：`e42d1937c0f1e7a69a72f0d7e45bbbb20ff1ae99` -> `42ce24275267a4056dff5a648b9cfa6478f0a96e`

## 环境与磁盘预检（`df -h`）

### macOS 宿主

- `/dev/disk3s1s1`（`/`）：Size `926Gi`，Avail `56Gi`
- `/dev/disk7s1`（`/Volumes/AgentStorage`）：Size `931Gi`，Used `910Gi`，Avail `21Gi`（98%）
- `OrbStack:/OrbStack`（`/Users/silencehan/OrbStack`）：Size `112Gi`，Used `58Gi`，Avail `53Gi`（53%）

### OrbStack Linux

- `/dev/vdb1`（`/`，含 `/var/tmp`）：Size `112G`，Used `59G`，Avail `54G`（53%）
- 金源依赖 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 大小：`7.3G`
- 独占副本路径：`/var/tmp/fm-pre-2634-rebind-2716/packages`（由 `cp -a` 从金源复制，用时 1m3s；经 `realpath` 核对 `formal_math/.lake/packages` 与 `formal_math/.lake/packages/mathlib` 均指向独占副本，内部无指向 `/mnt/mac` 或 `/Volumes/AgentStorage` 的符号链接）
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程只读，未做任何写入、`git fetch` 或建工作树。

## 六项阻断清单核验结果

1. **谱系：通过**
   - `git merge-base --is-ancestor e42d1937c0f1e7a69a72f0d7e45bbbb20ff1ae99 95bcb39a424c9ef574b3178c9b4e1a4d6610737d`：退出码 0
   - `git merge-base --is-ancestor 95bcb39a424c9ef574b3178c9b4e1a4d6610737d 5d057a14428273567a6140b100aaafc9af20f4db`：退出码 0
   - `git merge-base --is-ancestor 42ce24275267a4056dff5a648b9cfa6478f0a96e 5d057a14428273567a6140b100aaafc9af20f4db`：退出码 0
   - `git merge-base --is-ancestor e42d1937c0f1e7a69a72f0d7e45bbbb20ff1ae99 42ce24275267a4056dff5a648b9cfa6478f0a96e`：退出码 0
   - `git ls-remote origin refs/heads/main`（核验初与发评论前两次读回）：退出码 0，均为 `42ce24275267a4056dff5a648b9cfa6478f0a96e`（等于 `new_base`）。

2. **改动面：通过**
   - `git diff --name-only <new_base> <new_head>`：退出码 0，恰为 7 个文件：
     - `formal_lab/ChanLab/Proved/Tower/BlockLengthBounds.lean`（blob `c2b71f2cad0347cdad6b2f3d20da7d2ab4647b39`）
     - `formal_lab/ChanLab/Proved/Tower/DepartureAuto.lean`（blob `177f86b0d6bc7ccb9fa0214502055932002f3205`）
     - `formal_lab/ChanLab/Proved/Tower/LiveTail.lean`（blob `db1008f2b54defaac8f2b1fa73ed6065f8a60dbe`）
     - `formal_lab/ChanLab/Proved/Tower/SettledParity.lean`（blob `d6b36aa53d1876c977bf24070a03fa09979a3464`）
     - `formal_lab/ChanLab/Proved/Tower/ShapeCases.lean`（blob `a18d74b5f81c8b3066f0d8ad687e7b552954dcde`）
     - `formal_lab/ChanLabTools/TowerShape.lean`（blob `e10048ee58585c7722e489ee0612dfc8b7613cce`）
     - `formal_lab/ledger.jsonl`
   - 六个 Lean 文件在 `verified_head` 与 `new_head` 上 blob 逐一相同。
   - `git diff <new_base> <new_head> | git patch-id --stable`：`631f5814c3ff22b9901bd6dac2fdb6ac8fed5a41`。

3. **台账合并：通过**
   - 脚本 `verify_git_and_ledger.py`（`python3 -I`，退出码 0）：
     - `new_base` 行数 404（无重行）
     - `verified_head` 相对 `verified_base` 新增 73 行，删除 0 行，与 `new_base` 交集 0 行
     - `new_head` 行数 477，行集合与上述两者并集逐字节一致
     - `name` 字段 477 项无重复且按字典序升序排列
     - 文件以单个换行符结尾。

4. **研究库在新头上构建与核验：通过**
   - 脚本 `run_step4.sh`（工具链 Lean v4.36.0，`LEAN_NUM_THREADS=4`，`MATHLIB_NO_CACHE_ON_UPDATE=1`）：
     - `cd formal_lab && lake build --wfail ChanLab ChanLabTools`：退出码 0，`Build completed successfully (1970 jobs).`（日志 `step4a-lake-build.log`）
     - `python3 -I formal_lab/tools/lab.py admit --check`：退出码 0，输出 `LAB GREEN OK 477`（日志 `step4b-admit-check.log`）；台账前后 SHA-256 均为 `ef5ff0ff55cad44e678c7e6d47d7fbdedf0e76d43e60bdbd9cdcdcc75e98f03d`，`git status --porcelain formal_lab/ledger.jsonl` 为空
     - `#print axioms`（`lake env lean check_axioms.lean`，退出码 0，日志 `step4c-axioms.log`）：
       - `ChanLab.Tower.zigzag_liveConfirmedRow_stable_of_extendsLastSeg`：`[propext, Classical.choice, Quot.sound]`
       - `ChanLab.Tower.zigzag_upgrade_block_length_le_19`：`[propext, Classical.choice, Quot.sound]`

5. **新头检查：通过**
   - `gh api repos/Newchanlun/NewChanlun/commits/5d057a14428273567a6140b100aaafc9af20f4db/check-runs?per_page=100`（退出码 0，完整结果 `check-runs.json`，共 51 条）：
     - `ci-ok`：ID `148290401785`，`completed/success`，`app.id=15368`
     - `DevSkim`：ID `148287244316`，`completed/success`，`app.id=15368`
     - `formal-lab`：ID `148287254674`，`completed/success`，`app.id=15368`
   - `gh run view --repo Newchanlun/NewChanlun --job 148287254674 --log`（退出码 0，日志 `formal-lab-job-148287254674.log`）：
     - 含 `LAB GREEN OK 477`
     - 含 `LAB SELFTEST GREEN 45/45`
     - `Small-model tool selftest` 末行为 `{"selftest":"通过"}`。

6. **人工确认路径：通过**
   - `verified_base..new_base` 改动 6 个路径（全部位于 `formal_lab/` 下），零命中 `.agents/playbooks/shipping.md` 所列「实盘下单与资金」与「密钥与凭证」两类规则。
   - `new_base..new_head` 改动 7 个路径（全部位于 `formal_lab/` 下），零命中上述两类规则。

## 观察

- 本 PR 与主干 #2714 的新增 Lean 文件均位于 `ChanLab.Tower` 命名空间，合并后经全量 `lake build --wfail ChanLab ChanLabTools` 与 `lab.py admit --check` 验证无重名声明或导入冲突，构建任务数由原独审时的 1960 项增至 1970 项，台账由 404 行增至 477 行。
- 任务目录文件列表：`REPORT.md`、`pr_comment.md`、`verify_git_and_ledger.py`、`verify_git_and_ledger.json`、`run_step4.sh`、`step4a-lake-build.log`、`step4b-admit-check.log`、`step4c-axioms.log`、`check-runs.json`、`formal-lab-job-148287254674.log`、`shipping.md`。
