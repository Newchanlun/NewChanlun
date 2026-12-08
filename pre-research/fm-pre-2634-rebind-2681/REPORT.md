# PR #2681 非作者重绑定核验报告

重绑定核验：PASS

- 核验者：gemini-4-neon / medium，Mac 独立进程，非作者
- 仓库：Newchanlun/NewChanlun
- PR 评论：https://github.com/Newchanlun/NewChanlun/pull/2681#issuecomment-7529448064
- 原审评论：https://github.com/Newchanlun/NewChanlun/pull/2681#issuecomment-7529178396
- `head_sha`：`fdb3cdfc7a699a10103bf3c71ea8fee320b126ca`
- `base_sha`：`931fe91b72cac43d9a13d4e26d650a731cd3fc2f`
- `base_branch`：`main`
- `patch_id`：`a7a7bed052dac32dcbb6fd08c18bb697b69b0276`
- `verified_head -> new_head`：`da90b7972d1fbc3afe57d3c6d83231a4bf641dc4 -> fdb3cdfc7a699a10103bf3c71ea8fee320b126ca`
- `verified_base -> new_base`：`452c9276cf6bd2e8c57f393d39af854d80b6da55 -> 931fe91b72cac43d9a13d4e26d650a731cd3fc2f`

## 起始磁盘空间（df -h）

### Mac 宿主

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    58Gi    22%    459k  607M    0%   /
/dev/disk3s5         926Gi   824Gi    58Gi    94%     16M  607M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   908Gi    23Gi    98%     13M  244M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux（ubuntu arm64）

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   55G  52% /
tmpfs            13G  144K   13G   1% /tmp
```

## 核验明细（六项阻断清单）

1. 谱系：通过。`git merge-base --is-ancestor` 四对均退出 0；`git ls-remote origin refs/heads/main` 在核验前后均返回 `931fe91b72cac43d9a13d4e26d650a731cd3fc2f`（退出码 0）。日志见 `check123.log`。
2. 改动面：通过。`git diff --name-only 931fe91b72cac43d9a13d4e26d650a731cd3fc2f fdb3cdfc7a699a10103bf3c71ea8fee320b126ca` 恰为 `formal_lab/ChanLab/Proved/Tower/Prefix.lean`、`formal_lab/ChanLab/Proved/Tower/PrefixCases.lean`、`formal_lab/ChanLabTools/TowerPrefix.lean`、`formal_lab/ledger.jsonl` 四个路径（退出码 0）。三个 Lean 文件在 `verified_head` 与 `new_head` 上的 blob 哈希逐一相同：
   - `formal_lab/ChanLab/Proved/Tower/Prefix.lean`：`bf84c738fce599cbee9dbdb4e60b3db28a620682`
   - `formal_lab/ChanLab/Proved/Tower/PrefixCases.lean`：`e932aa2464ec82817e475160cbf0f13a639a12c4`
   - `formal_lab/ChanLabTools/TowerPrefix.lean`：`713e34672d4f47d9dff1c1aed754e7b774ca1857`
3. 台账合并：通过。`python3 -I check_git_and_ledger.py` 核验 `new_head` 上的 `formal_lab/ledger.jsonl` 恰为 `new_base` 229 行（逐字节不变）与 `verified_head` 相对 `verified_base` 新增 42 行（逐字节不变）的并集，无删除，无交集，共 271 行，无重复名字，按名字升序，且工作树字节与 `new_head` 完全一致（退出码 0）。
4. 入库检查：通过。
   - `cd formal_lab && lake build --wfail ChanLab ChanLabTools` 退出 0（1932 jobs），日志见 `lab_build.log`。
   - `python3 -I formal_lab/tools/lab.py admit --check` 输出 `LAB GREEN OK 271`（退出码 0），前后 `sha256sum formal_lab/ledger.jsonl` 均为 `635d2fa152430ba2d8b84fe717d4bf0dbfd9f008812aa332503ccbd0373d7fe0`，`git status --porcelain formal_lab/ledger.jsonl` 为空，日志见 `lab_admit_check.log`。
   - `python3 -I formal_lab/tools/lab.py selftest` 退出 0，末行 `LAB SELFTEST GREEN 45/45`，日志见 `lab_selftest.log`。
5. 公理：通过。`cd formal_lab && lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2681/check_axioms.lean` 退出 0，日志见 `axioms.log`：
   - `ChanLab.Tower.confirmedCuts_stable`：`[propext, Classical.choice, Quot.sound]`
   - `ChanLab.Tower.canonicalCuts_stable_nocap`：`[propext, Classical.choice, Quot.sound]`
   - `ChanLab.Tower.canonicalCuts_stable_same0`：`[propext, Classical.choice, Quot.sound]`
   - `ChanLab.Tower.carry_unconfirmed_tower_rewritten`：`[propext, Quot.sound]`
6. 连累主线：通过。
   - 首次 `cd formal_math && lake build --wfail` 退出 0（3966 jobs），日志见 `fm_build_1.log`。
   - 全部研究库检查完成后第二次 `cd formal_math && lake build --wfail` 退出 0（3966 jobs），仅重放 `Chan.Smoke` 信息，无任何 `Chan` 模块重编，日志见 `fm_build_2.log`。
   - `git status --porcelain -- formal_math/` 输出为空（退出码 0），日志见 `fm_status.log`。

## 观察

- `patch_id` 由 `cd787665963141ff72e873905e18cd5e8430961d` 变为 `a7a7bed052dac32dcbb6fd08c18bb697b69b0276`，实测仅源于合入 PR #2679 后 `formal_lab/ledger.jsonl` 上下文行变化，三个 Lean 文件内容未发生任何改动。
- 全程在 OrbStack Linux `/var/tmp/fm-pre-2634-rebind-2681/` 稀疏克隆与独占依赖副本中执行，收尾已清理该目录，未修改共享主检出与只读金源缓存。

## 产物清单

- `REPORT.md`：本核验报告
- `pr_comment.md`：已发布的 PR 评论正文
- `check_git_and_ledger.py`：第 1、2、3 项核对脚本
- `check_axioms.lean`：第 5 项公理核对脚本
- `check123.log`、`fm_build_1.log`、`lab_build.log`、`lab_admit_check.log`、`lab_selftest.log`、`axioms.log`、`fm_build_2.log`、`fm_status.log`：各步骤实测日志
