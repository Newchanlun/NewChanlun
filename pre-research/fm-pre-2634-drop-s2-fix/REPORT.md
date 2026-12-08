# #2634 第二段返修报告

甲步全量找到 5 条直接未用、5 条空传。原验收指出的四个直接调用者均被找到；继续迭代又找到第二层的 `stepPivots_hasPeakGe_self.hw_scan`。在隔离克隆中删除这六条前提及 26 处对应调用实参，`lake build --wfail` 退出 0。

- 分支：`infra/fm-lab-drop`；[PR #2644](https://github.com/Newchanlun/NewChanlun/pull/2644)
- 起始头：`6e09ecafa4e827754e96e3de1d1d8b48d01c9028`
- 开工基线：`f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`；开工时 `git merge --no-edit origin/main` 报 `Already up to date.`
- 最终基线：`dbb91e0dbb40e51c31210d7258e54891cb4b56ec`；推送读回发现主干已前进到 #2637，随即合入并重跑基线相关检查。
- 返修提交：`edc52bdfc139962f4c0097e5944248af2fa0e8cc`；最终头：`78bd371bd4e9ccdbe913bcd88f4493bb46283cbd`
- 推送：最终头已推送，并从远端读回分支头与基线。

## 改动

Lean 按已精化证明项记录每个前提出现的位置。只有每次出现都原样占用常量的参数位，且这些参数均已判多余，才把此前提纳入不动点。后续绑定类型或结论依赖该前提时不传播。结果保留原字段；多余行增加 `via` 与 `group`，表头分别计直接未用和空传。`--emit` 保留直接未用项的处理，空传行仍判多余，但跳过入库并记录原因。新增链式、混用、改写与删参对照夹具，并检查只输出 C 时不会丢失中间依赖。

## 甲步全量读数

命令：`python3 -I formal_lab/tools/sm.py drop --out "$task/drop.jsonl"`，退出 0。最终基线重跑的全部数据行与初跑逐字节一致。输出 8,395 个数据行：多余 10、未决 7,734、不支持 651、必要 0（本次只跑甲步）。结果按完整行分为 [01](drop-01.jsonl.txt)、[02](drop-02.jsonl.txt)、[03](drop-03.jsonl.txt)、[04](drop-04.jsonl.txt) 四片，只有第 1 片含表头，每片小于 1 MiB。`.txt` 后缀使镜像脚本收录原始 JSON Lines。[分组原始字段](drop-summary.json)

前提下标按定理全部绑定从 0 开始。四个单成员组如下，组名等于表中唯一成员：

| 组和唯一成员 | 前提 |
| :--- | :--- |
| `Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end#5` | `_hlast` |
| `Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp#4` | `_hdisj` |
| `Chan.Proofs.PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint#4` | `_hdisj` |
| `_private.Chan.Proofs.DivergenceLimitsExtremeRef.0.Chan.Proofs.DivergenceLimitsExtremeRef.mem_samples_iff#2` | `_hw` |

第 5 组：`_private.Chan.Proofs.PenStateMachine.0.Chan.Proofs.PenStateMachine.rewindPivots_spec#5`。下表所有定理共享组名中的私有前缀，前提均为 `hw_scan`。

| 成员 | 原样传给 |
| :--- | :--- |
| `rewindPivots_spec#5` | 直接未用 |
| `rewindPivots_peak_persist#6` | `rewindPivots_spec#5` |
| `stepPivots_preserves_time_ord#12` | `rewindPivots_spec#5` |
| `stepPivots_preserves_hasPeakGe_all#6` | `rewindPivots_spec#5` |
| `stepPivots_preserves_clusterComplete#8` | `rewindPivots_spec#5` |
| `stepPivots_hasPeakGe_self#5` | `stepPivots_preserves_hasPeakGe_all#6` |

## 整组真删

[完整补丁](group-delete-diff.txt)只用于隔离克隆的 `formal_math/Chan/Proofs/PenStateMachine.lean`。在开工基线 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d` 对应的主线源码上应用补丁，随后运行 `cd formal_math && lake build --wfail`，退出 0，重编 `Chan.Proofs.PenStateMachine`，无警告。[构建日志](group-delete-build.log) 另外四组沿用上一轮独立验收，不重复删验。

观察：按验收先列出的五条试删，在修改后的 `Chan/Proofs/PenStateMachine.lean:2479:26` 得到原文 ``Variable name `hw_scan` is not explicitly referenced.``，退出 1。[第一层对照日志](first-level-only-build.log) 对应原始行 2480；调用在原始行 2488。补上这一层及其三处调用实参后，完整组通过，未留下额外的 `have` 警告。

## 推送前自查

| 命令 | 退出码 | 结果 |
| :--- | ---: | :--- |
| `python3 -I formal_lab/tools/lab.py admit --check` | 0 | [LAB GREEN OK 69](admit.log) |
| `python3 -I formal_lab/tools/lab.py selftest` | 0 | [LAB SELFTEST GREEN 29/29](lab-selftest.log) |
| `python3 -I formal_lab/tools/sm.py selftest` | 0 | [通过，含空传链与严格构建对照](sm-selftest.log) |
| `python3 -I formal_lab/tools/sm.py table --space zigzag --len 6 --out "$task/table.jsonl"` | 0 | [3,618 行](table.log) |
| `python3 -I formal_math/verification/precheck/precheck.py "$PWD" dbb91e0dbb40e51c31210d7258e54891cb4b56ec 78bd371bd4e9ccdbe913bcd88f4493bb46283cbd infra/fm-lab-drop` | 0 | [PRECHECK GREEN OK](precheck.log) |
| `cd formal_math && lake build --wfail` | 0 | [在最终基线仅重放 Chan.Smoke 信息，无重编](final-build.log) |
| `git diff --check` 与 `git diff --cached --check` | 0 | 提交差分仅在授权路径；[分支差分清单](branch-diff.txt) |

合入 #2637 只新增 15 个审计模块，返修代码、真删涉及的主线文件、构建配置与自测输入不变，因此复用台账检查、两个自测、段表及真删日志。合入后预检通过，随后运行一次严格构建，再重跑甲步和无重编检查。[基线预热日志](rebase-warmup.log)

## 环境与观察

[Mac 开工 `df -h`](df-mac.txt)：系统卷可用 60 GiB，AgentStorage 可用 19 GiB。Orb 原生目录复制前可用 58 G；[复制后 `df -h /var/tmp`](df-orb.txt)。从金源复制一个独占依赖目录，`formal_math`、`formal_lab` 和真删克隆共用任务副本，未并行运行 Lake 构建。使用 `scripts/fm_env.sh` 定位 Lean 4.36.0 及 Lake 5.0.0，`LEAN_NUM_THREADS=4`。初始严格构建退出 0，无 Mathlib 源码重编。检出保持稀疏，通过 `git cat-file blob` 补齐门禁工作流对象，未检出 `.github/`。

空传追踪只针对所选模块中可读的定理证明项；经 `have` 改写再传不追踪。多根经调用者相连时，组以排序最小的直接未用前提命名，避免把同删依赖拆开。
