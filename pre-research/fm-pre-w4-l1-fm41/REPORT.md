# FM-41（#2718，M17 背驰与区间套）证明阶梯第一级报告

- 票号：Newchanlun/NewChanlun#2718
- 基线：`2663371682bef0190d9b2f47372d38bd724701f3`
- 分支：`proof/fm-w4-fm41`
- 头提交：`f555201454423717167bf1d86b59b2419bf38a56`
- 作者模型：gemini-4-neon
- 依赖方式：按基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」普通构建，从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 使用 `cp -a` 拷入 OrbStack Linux 原生 Btrfs 目录 `/var/tmp/fm-pre-w4-l1-fm41/packages`（保持只读权限未写依赖，未重编 Mathlib），由 `formal_math/.lake/packages` 软链指向并通过 `realpath` 核对；收尾确认无挂载点后清理工作目录。

## 磁盘空间记录（启动时 `df -h`）

Mac 宿主机：`/` 与 `/System/Volumes/Data` 可用 55Gi，`/Volumes/AgentStorage` 可用 18Gi（已用 99%），`/Users/silencehan/OrbStack` 可用 53Gi。
OrbStack Linux（`ubuntu`）：`/`（`/dev/vdb1`，btrfs）总容量 111G，已用 59G，可用 53G（53%）。

## 交付文件

1. `formal_math/Chan/Proofs/DivergenceBasics.lean`：1248 行，SHA-256 `fbaff9926b37bcfa64571581040b057f677ebf88e034ec4123f415216c8dedb7`。
   - 公开声明与冻结件 `pack/w4-stmts/Fm41Frozen.lean`（SHA-256 `d11b1a610b2a20d4f8dadb11e51cdeaa07a4c8bb7f20f9b74dec044d6f284e02`）逐条核对一致（24 条定理名称、绑定元、类型与文档串完全匹配，无额外公开声明，无禁用构造）。
   - `#print axioms` 核查：全部 24 条定理仅依赖 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
2. `formal_math/ChanTest/DivergenceWitnesses.lean`：1086 行，SHA-256 `3f165baddd2f808128e15edd2de6ae768891251318208ed05ea404508aa90033`。
   - 与冻结件 `pack/w4-stmts/Fm41Witnesses.lean` 逐字节一致，改动 0 行。
   - 全部 12 条见证通过内核编译与 `#print axioms` 核查（仅依赖 `[propext, Classical.choice, Quot.sound]`）。

## 逐条证明统计

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---|---|---|---:|---:|
| 1 | `evalForce_causal` | 已证 | 6 | 1 |
| 2 | `forceWeaker_causal` | 已证 | 2 | 1 |
| 3 | `passes_causal` | 已证 | 12 | 1 |
| 4 | `divJudge_indepOfIndex` | 已证 | 1 | 1 |
| 5 | `divJudge_mirrorEquiv` | 已证 | 155 | 1 |
| 6 | `divOnline_delayedCausal` | 已证 | 2 | 1 |
| 7 | `trendWindow_consolWindows_disjoint` | 已证 | 10 | 1 |
| 8 | `trendDiv_consolDiv_disjoint` | 已证 | 12 | 1 |
| 9 | `trendEndClassify_disjoint` | 已证 | 3 | 1 |
| 10 | `trendDiv_later_first_lt_last` | 已证 | 15 | 1 |
| 11 | `divergentExit_internalReversal_gates_disjoint` | 已证 | 2 | 1 |
| 12 | `trendSide_eq_classifyTrend` | 已证 | 41 | 1 |
| 13 | `trendSide_sameScope_eq_classifyTrend` | 已证 | 2 | 1 |
| 14 | `no_firstPoint_without_independent_exit` | 已证 | 11 | 1 |
| 15 | `confirmedCase_divergentExit_has_independent_exit` | 已证 | 57 | 1 |
| 16 | `oldTrend?_implies_post_turn_classification` | 已证 | 15 | 1 |
| 17 | `smallDivTriggersBigTurn_implies_sublevel_third` | 已证 | 36 | 1 |
| 18 | `nestedDivChain_singleton_iff` | 已证 | 1 | 1 |
| 19 | `strictNestedDivChain_singleton_iff` | 已证 | 1 | 1 |
| 20 | `nestedDivChain_pairwise_nested` | 已证 | 16 | 1 |
| 21 | `strictNestedDivChain_pairwise_strict` | 已证 | 27 | 1 |
| 22 | `divOnline_two_way_extension` | 已证 | 33 | 1 |
| 23 | `divConfirmed_return_by_projection` | 已证 | 2 | 1 |
| 24 | `divTouchedCore_return_by_projection` | 已证 | 1 | 1 |

统计：24 条定理证出 24 条，0 条未证出；12 条见证通过 12 条。

## 全包构建与推送

- 全包构建：`LEAN_NUM_THREADS=4 lake --offline build --wfail` 在分支头 `f555201454423717167bf1d86b59b2419bf38a56` 完成 4008 项作业，退出码 `0`（日志 `full_build.log`）。
- 推送验证：`origin/proof/fm-w4-fm41` 远端头提交经 `gh api` 核对为 `f555201454423717167bf1d86b59b2419bf38a56`。
- 清理：确认无任何挂载点后删除 OrbStack `/var/tmp/fm-pre-w4-l1-fm41`。
