独立验收：PASS

verifier: `gpt-6.2-astra / xhigh`  
head_sha: `78bd371bd4e9ccdbe913bcd88f4493bb46283cbd`  
base_sha: `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`  
base_branch: `main`  
patch_id: `fb09034655b94dea22cfd5cd7365779db21d7ed4`

1. 范围通过。独立克隆的 `git diff --name-status` 只列出 `formal_lab/` 内 8 个文件，未涉及 `ledger.jsonl` 或 `ChanLab/`。
2. 自查通过。三条命令均退出 0，输出分别为 `LAB GREEN OK 69`、`LAB SELFTEST GREEN 29/29` 和 `{"selftest":"通过"}`。
3. 分组删参通过。甲步独立得到 5 组 10 行；四个单行组及 `rewindPivots_spec#5` 六行组分别实删，本轮五次 `lake build --wfail` 均退出 0。六行组[补丁](./group-diff.txt)删除 6 个形参及 26 处实参，[日志](./group.log)确认重新编译了 `Chan.Proofs.PenStateMachine`。
4. 空传判定通过。[自制夹具](./fixture-addition.lean)中，既传又用的前提为 `necessary`，经 `have` 反转等式再传的前提为 `undecided`；三层原样传递均为 `redundant`，同组，根的 `via` 为空，另外两项各指向直接被调者。
5. 必要性见证通过。在 32 条 `necessary` 中从第 2 条起每隔 6 条取样，选第 2、8、14、20 条，均与首轮不同；四份原见证及[按原定理另写的断言](./Independent.lean)经 `lake env lean` 均退出 0，逐例确认其余前提为真，被删前提与结论为假。
6. 第一段通过。冻结 base 与 head 的六段表各有 3,618 个数据行，按原序逐行字节相同，表头也相同；`allTriplesOverlap` 在 3 至 5 段的最小见证键为 `[1, 0, 3, 2]`。
7. 主线隔离通过。原样 head 在工具运行前后两次 `lake build --wfail` 均退出 0；后一次只重放 `Chan.Smoke`，无模块重编，`git diff --exit-code HEAD -- formal_math` 退出 0。

**观察。** 第一轮的阻断已消除。六行组中，`stepPivots_hasPeakGe_self.hw_scan` 通过 `stepPivots_preserves_hasPeakGe_all.hw_scan` 间接连到根；按组删除覆盖了这层调用。本结论绑定上述提交对，开工时 PR 头即该 head。

[本轮 PR 评论](https://github.com/Newchanlun/NewChanlun/pull/2644#issuecomment-7509456676)

### 第 3 项：哪些调用需要一起删

每次从冻结 head 原样的 `formal_math/` 源码开始，在隔离的 `trial` 树里只应用一组补丁，然后在该树的 `formal_math/` 运行默认全目标 `lake build --wfail`。四个单行组沿用首轮的删参补丁，但所有构建与日志均为本轮独立生成，不继承首轮退出码。

| 组根（省略命名空间） | 删除形参 | 删除调用实参 | 本轮补丁及严格构建 |
|:--|--:|--:|:--|
| `window_exit_implies_firstExit_of_extreme_at_end#5` | 1 | 0 | [补丁](./singleton-1-diff.txt)、[退出 0](./singleton-1.log) |
| `item5_tu12_unique_decomp#4` | 1 | 0 | [补丁](./singleton-2-diff.txt)、[退出 0](./singleton-2.log) |
| `item6_r10_unique_decomp_disjoint#4` | 1 | 0 | [补丁](./singleton-3-diff.txt)、[退出 0](./singleton-3.log) |
| `mem_samples_iff#2` | 1 | 14 | [补丁](./singleton-4-diff.txt)、[退出 0](./singleton-4.log) |
| `rewindPivots_spec#5` | 6 | 26 | [补丁](./group-diff.txt)、[退出 0](./group.log) |

[分组明细](./groups.json)保存每个前提的全名、下标和调用边。复现六行组：在同一 head 的临时检出中执行 `git apply /证据目录/group-diff.txt`，再到 `formal_math/` 运行 `lake build --wfail`。

### 第 4、5 项：对照证明项与实际输入

[夹具读数](./fixture-check.log)中，链按 `aLeaf → mHop → zAnchor` 调用，组名为 `ChanLabTools.DropSamples.ReviewR2.zAnchor#4`。同一夹具的 `mixed` 用 `hi.trans (zAnchor z i hi)` 同时制造直接使用和原样传参；`transformed` 先把 `0 = i` 反转为 `i = 0` 再传。两者均未误入该组。

| 本轮行号 | 原定理 | 被删前提 | 见证价位键 |
|:--|:--|:--|:--|
| 2 | `altSeq_adjacent_dir` | `hb` | `[0,1]` |
| 8 | `zigzag_thirdEvent_iff` | `hb` | `[0,1,0,3,2]` |
| 14 | `zigzag_triple_overlaps_iff` | `hc` | `[1,0,3,2]` |
| 20 | `zigzag_triple_overlaps_iff_up` | `hb` | `[0,1,0,3,2]` |

[抽样原行](./selected.json)保留原表中的键、实参及各见证路径。四份原见证在 `DropWitnesses/`；[独立断言](./Independent.lean)从原定理重新写出要核的命题，只从输出取输入和被删前提的位置。四份见证与独立断言均由 Lean 内核运行，[独立断言日志](./independent.log)。

### 第 6、7 项：基线及主线

[对表日志](./table-comparison.log)比较表头字段，并逐行按原字节比较包括行序在内的全部数据。原始表保存在外置盘本目录的 `base-table.jsonl.gz` 与 `head-table.jsonl.gz`。[首次主线构建](./initial.log)、[工具运行后的构建](./final.log)和受跟踪文件检查均在未做删参、未加夹具的原样 head 上完成。

### 开工磁盘与执行环境

开工时 macOS 的 `df -h /Users/silencehan/Projects/NewChanlun /Volumes/AgentStorage`：

```text
Filesystem      Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s5   926Gi   821Gi    60Gi    94%     16M  631M    2%   /System/Volumes/Data
/dev/disk7s1   931Gi   912Gi    19Gi    98%     12M  198M    6%   /Volumes/AgentStorage
```

OrbStack 执行 `df -h /var/tmp` 的开工读数为 `/dev/vdb1 115G 57G 58G 50% /`，复制依赖后为 `115G 64G 51G 57% /`。任务在 Orb 原生 `/var/tmp/fm-pre-2634-verify-2644-r2/` 建无 blob 稀疏克隆，保留完整提交历史，只检出 `formal_math`、`formal_lab` 和 `scripts` 的目录内容。独立算得的 [patch-id](./patch-id.log) 与任务书相同，[路径差分](./scope.log)覆盖冻结提交对。

从只读金源 `golden-packages-v4.36.0` 复制唯一一份本轮依赖到任务目录 `packages/`。主线与研究包共用此副本，核对了入口、Mathlib 实际路径及副本内的链接。主线在原样 head 首次构建；基线与删参树仅用写时复制复用本轮生成的主线构建产物。基线研究包按基线自身源码构建。工具链由 `scripts/fm_env.sh` 定位，为 Linux aarch64 的 Lean 4.36.0；`LEAN_NUM_THREADS=4`，各次 Lake 构建串行执行。未运行七步闸门，托管 CI 由主控另核。

