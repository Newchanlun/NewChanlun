# PR #2687 追平主干后的非作者重绑定核验报告

重绑定核验：PASS

- `verifier`: `gemini-4-neon / medium，Mac 独立进程，非追平作者`
- `pr`: `https://github.com/Newchanlun/NewChanlun/pull/2687`
- `comment`: `https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7536193126`
- `head_sha`: `c20d6e74fd1a96b2f64077958e0a9382befb4bca`
- `base_sha`: `df15b54b2ff28dc41614e80c141cd0f662aa8b10`
- `base_branch`: `main`
- `patch_id`: `7f5331e2882d738e2c87bfe0e345c667d0140a70`
- `verified_head -> new_head`: `16f0484dfd6db71c6d94e60cda389d0229933e19 -> c20d6e74fd1a96b2f64077958e0a9382befb4bca`
- `verified_base -> new_base`: `e5cc437a8884bdab33d85c76bb1093618b98c27f -> df15b54b2ff28dc41614e80c141cd0f662aa8b10`
- 第四轮非作者 `PASS+NOTES`：`https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7535930664`

## 磁盘余量（核验前 `df -h`）

Mac 宿主机：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    57Gi    22%    459k  598M    0%   /
/dev/disk3s5         926Gi   824Gi    57Gi    94%     16M  598M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   909Gi    22Gi    98%     13M  230M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   55G  52% /
mac             932G  910G   22G  98% /Volumes
```

## 五项阻断清单逐项核验

1. **谱系**：通过
   - `git merge-base --is-ancestor e5cc437a8884bdab33d85c76bb1093618b98c27f 16f0484dfd6db71c6d94e60cda389d0229933e19` 退出 `0`
   - `git merge-base --is-ancestor 16f0484dfd6db71c6d94e60cda389d0229933e19 c20d6e74fd1a96b2f64077958e0a9382befb4bca` 退出 `0`
   - `git merge-base --is-ancestor df15b54b2ff28dc41614e80c141cd0f662aa8b10 c20d6e74fd1a96b2f64077958e0a9382befb4bca` 退出 `0`
   - `git merge-base --is-ancestor e5cc437a8884bdab33d85c76bb1093618b98c27f df15b54b2ff28dc41614e80c141cd0f662aa8b10` 退出 `0`
   - `git ls-remote origin refs/heads/main` 两次核验（核验开始与发评前）均返回 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`（退出 `0`）

2. **最终树差分**：通过
   - `git diff --raw --no-renames --no-abbrev df15b54b2ff28dc41614e80c141cd0f662aa8b10 c20d6e74fd1a96b2f64077958e0a9382befb4bca` 与 `git diff --raw --no-renames --no-abbrev e5cc437a8884bdab33d85c76bb1093618b98c27f 16f0484dfd6db71c6d94e60cda389d0229933e19` 经 `cmp -s` 逐字节相同（退出 `0`）
   - `git diff df15b54b2ff28dc41614e80c141cd0f662aa8b10 c20d6e74fd1a96b2f64077958e0a9382befb4bca | git patch-id --stable` 返回 `7f5331e2882d738e2c87bfe0e345c667d0140a70`（退出 `0`）

3. **追平范围**：通过
   - `git diff --name-only --diff-filter=MDRT e5cc437a8884bdab33d85c76bb1093618b98c27f df15b54b2ff28dc41614e80c141cd0f662aa8b10 -- formal_math` 输出 0 行（退出 `0`）
   - `git diff --name-only e5cc437a8884bdab33d85c76bb1093618b98c27f df15b54b2ff28dc41614e80c141cd0f662aa8b10 -- formal_lab` 输出 0 行（退出 `0`）
   - 核对新增文件共 9 个（全为 `A`）：`formal_math/Chan/Proofs/{CarryNineBasics,LivenessBasics,PenBasics,SameLevelNoCapBasics}.lean` 与 `formal_math/ChanTest/{CarryNineBoundaryWitnesses,CarryNineWitnesses,LivenessWitnesses,PenBasicsWitnesses,SameLevelNoCapWitnesses}.lean`

4. **研究库新头验证**：通过
   - 工具链经 `scripts/fm_env.sh` 解析为 `/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin/{lean,lake}`，依赖独占副本经 `cp -a` 复制到 OrbStack 原生文件系统并通过 `realpath` 隔离核对。
   - `cd formal_lab && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools`：退出 `0`（1934 jobs，28s，日志见 `lake-build.log`）。
   - `python3 -I formal_lab/tools/lab.py admit --check`：输出 `LAB GREEN OK 283`，退出 `0`，`formal_lab/ledger.jsonl` 前后 SHA-256 均为 `2f2afcfb81229eea412a0771de7f6f1196284cf5375cf63a066fe82ac74d0821`，`git status --porcelain` 为空（日志见 `admit-check.log`）。
   - `python3 -I formal_lab/tools/sm.py selftest`：末行输出 `{"selftest":"通过"}`，退出 `0`（2m45s，日志见 `sm-selftest.log`）。

5. **新头检查**：通过
   - `gh api --paginate "repos/Newchanlun/NewChanlun/commits/c20d6e74fd1a96b2f64077958e0a9382befb4bca/check-runs?per_page=100"`（退出 `0`）
   - `ci-ok`：id `147942299808`，`app.id` `15368`，`completed/success`
   - `DevSkim`：id `147941045246`，`app.id` `15368`，`completed/success`

## 观察与清理

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 与金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 全程未做任何写入。
- OrbStack 工作目录 `/var/tmp/fm-pre-2634-rebind-2687` 已在发评后清理完成。
- 日志文件均保存在 `/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2687/`（`lake-build.log`、`admit-check.log`、`sm-selftest.log`、`pr-comment.md`、`REPORT.md`）。
