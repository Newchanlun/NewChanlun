# PR #2710 追平主干后的非作者重绑定核验报告

## 结论与绑定信息

- 结论：重绑定核验：PASS
- verifier：gemini-4-neon / medium，Mac 独立进程，非追平作者
- 仓库：`Newchanlun/NewChanlun`
- PR：https://github.com/Newchanlun/NewChanlun/pull/2710
- 原 `PASS+NOTES`：https://github.com/Newchanlun/NewChanlun/pull/2710#issuecomment-7547588496
- `head_sha`：`2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98`
- `base_sha`：`b32c089cc3566ec211e2c2eed4fa625200be49d8`
- `base_branch`：`main`
- `patch_id`：`8a918aad2430f95ec8eb6f0cb55c2ed1ef02475a`
- `verified_head -> new_head`：`3aff91fe090c5401d3648fba35c1a6c25fa21add -> 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98`
- `verified_base -> new_base`：`481c72f77b2b3087662ddcb14560c54b0ef64092 -> b32c089cc3566ec211e2c2eed4fa625200be49d8`

## 磁盘空间基线（`df -h`）

### macOS 宿主机

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s1s1       926Gi    15Gi    50Gi    24%   /
/dev/disk3s5         926Gi   832Gi    50Gi    95%   /System/Volumes/Data
/dev/disk7s1         931Gi   912Gi    19Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    65Gi    47Gi    59%   /Users/silencehan/OrbStack
```

### OrbStack Linux (`ubuntu`)

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   66G   48G  59% /
tmpfs            13G  300K   13G   1% /tmp
mac             927G  877G   50G  95% /mnt/mac
```

金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 实测 7.2G，OrbStack `/` 可用 48G，空间充裕。

## 六项阻断清单核验结果

1. 谱系：通过。
   - `git merge-base --is-ancestor 481c72f77b2b3087662ddcb14560c54b0ef64092 3aff91fe090c5401d3648fba35c1a6c25fa21add`：退出码 0。
   - `git merge-base --is-ancestor 3aff91fe090c5401d3648fba35c1a6c25fa21add 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98`：退出码 0。
   - `git merge-base --is-ancestor b32c089cc3566ec211e2c2eed4fa625200be49d8 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98`：退出码 0。
   - `git merge-base --is-ancestor 481c72f77b2b3087662ddcb14560c54b0ef64092 b32c089cc3566ec211e2c2eed4fa625200be49d8`：退出码 0。
   - `git ls-remote origin refs/heads/main`：退出码 0，读得 `b32c089cc3566ec211e2c2eed4fa625200be49d8`，与 `new_base` 一致。
   - 日志：`verify_git.log`。

2. 改动面：通过。
   - `git diff --name-only b32c089cc3566ec211e2c2eed4fa625200be49d8 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98`：退出码 0，恰为六个路径：
     - `formal_lab/ChanLab/Proved/Tower/WiderInvariance.lean`（blob `0fc1e622b7f6447d4689864d3bc2c4bd9e8cbb40`，两端一致）
     - `formal_lab/README.md`（blob `cf4191b67f583d21f2fb919a36312fdc29b6449b`，两端一致）
     - `formal_lab/tools/sm.py`（blob `878a7d47007cd4e26b8f5b43600dad5b4ee9479b`，两端一致）
     - `formal_lab/tools/sm_mine.py`（blob `55974c00811a86c78aa1cfa1eba8bb4b503f13f9`，两端一致）
     - `formal_lab/tools/smallmodel/tower_wider.json`（blob `8901fc3ddc7ae09b72e419230980462dcb88bc97`，两端一致）
     - `formal_lab/ledger.jsonl`
   - `git diff b32c089cc3566ec211e2c2eed4fa625200be49d8 2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98 | git patch-id --stable`：退出码 0，结果 `8a918aad2430f95ec8eb6f0cb55c2ed1ef02475a`。

3. 台账合并：通过。
   - 核对脚本 `verify_git.py`（退出码 0）逐字节比对四个提交的 `formal_lab/ledger.jsonl`：
   - `verified_base` 324 行，`verified_head` 329 行（新增 5 行，删除 0 行）：
     - `ChanLab.Tower.isShortThreeBreak_mapEmb`
     - `ChanLab.Tower.widerConfirmedRow_and_confirmedRow_mapEmb`
     - `ChanLab.Tower.widerConfirmedRow_mapEmb`
     - `ChanLab.Tower.widerConfirmedWalk_mapEmb`
     - `ChanLab.Tower.widerConfirmed_mapEmb`
   - `new_base` 363 行，`new_head` 368 行。
   - `new_head` 行集合恰为 `new_base` 363 行并上 PR 新增 5 行（逐字节相等），`name` 无重复，按 `name` 严格升序，文件以单个 `\n` 结尾。

4. 研究库在新头上构建与检查：通过。
   - 依赖副本由金源 `cp -a` 到 OrbStack 独占目录 `/var/tmp/fm-pre-2634-rebind-2710/repo/formal_math/.lake/packages`，`realpath` 核对无回指金源，`LEAN_NUM_THREADS=4`，`MATHLIB_NO_CACHE_ON_UPDATE=1`。
   - `cd formal_lab && lake build --wfail ChanLab ChanLabTools`：退出码 0，1948 jobs 完成。
   - `python3 -I formal_lab/tools/lab.py admit --check`：退出码 0，输出 `LAB GREEN OK 368`，`git status --porcelain -- formal_lab/ledger.jsonl` 与 `git diff --stat -- formal_lab/ledger.jsonl` 为空。
   - `#print axioms ChanLab.Tower.widerConfirmedRow_mapEmb`：退出码 0，输出 `'ChanLab.Tower.widerConfirmedRow_mapEmb' depends on axioms: [propext, Classical.choice, Quot.sound]`。
   - 日志：`verify_item4.log`。

5. 新头检查：通过。
   - `gh api "repos/Newchanlun/NewChanlun/commits/2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98/check-runs?per_page=100"`（退出码 0，共 51 项）确认：
     - `ci-ok`：ID `148198960635`，App `15368`，`completed/success`
     - `DevSkim`：ID `148196469170`，App `15368`，`completed/success`
     - `formal-lab`：ID `148196469041`，App `15368`，`completed/success`
   - `gh run view --repo Newchanlun/NewChanlun --job 148196469041 --log`（退出码 0，保存于 `formal-lab-job.log`）确认：
     - 包含 `LAB GREEN OK 368`
     - 包含 `LAB SELFTEST GREEN 45/45`
     - `Small-model tool selftest` 末行（第 1267 行）为 `{"selftest":"通过"}`
   - 日志：`verify_ci.log`、`check-runs.json`、`formal-lab-job.log`。

6. 人工确认路径：通过。
   - `verified_base..new_base`（5 个路径）与 `new_base..new_head`（6 个路径）均未命中 `.agents/playbooks/shipping.md` 中「实盘下单与资金」或「密钥与凭证」两类路径（0 命中）。

## 观察

- `verified_base..new_base`（`481c72f77b..b32c089cc3`）实际改动 5 个路径（`formal_math/README.md` 与 `formal_lab/` 的 4 个文件，对应 #2704 与 #2706），#2703 的改动已包含在 `verified_base` 中，不影响上述六项核验。

## 工件清单

- `verify_git.py` / `verify_git.log`：第 1、2、3、6 项与 `patch_id` 核对脚本及输出
- `verify_ci.py` / `verify_ci.log` / `check-runs.json` / `formal-lab-job.log`：第 5 项核对脚本、原始 API 响应与 `formal-lab` 日志
- `verify_item4.sh` / `verify_item4.log`：第 4 项构建、`admit --check` 与公理检查脚本及输出
- `shipping.md`：从 `new_head` 提取的 `.agents/playbooks/shipping.md` 只读副本
- `pr_comment.md`：发往 PR #2710 的评论正文

## 评论与收尾

- PR #2710 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2710#issuecomment-7547772799
- 已清理 OrbStack 工作目录 `/var/tmp/fm-pre-2634-rebind-2710/`
- 已执行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-2634-rebind-2710"`
