# FM-40b（#2625）证明阶梯第一级报告

任务分支：`proof/fm-w4-fm40b-struct-impulse`
基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`
头提交：`013da325dde307d95922650ec65ca5b0b4db043c`
作者模型：`gemini-4-neon`

## 磁盘与依赖环境

起始 `df -h`（macOS）：
- `/`（`/dev/disk3s1s1`）：926Gi 总量，15Gi 已用，31Gi 可用，34%
- `/System/Volumes/Data`（`/dev/disk3s5`）：926Gi 总量，851Gi 已用，31Gi 可用，97%
- `/Volumes/AgentStorage`（`/dev/disk7s1`）：931Gi 总量，912Gi 已用，19Gi 可用，98%
- `/Users/silencehan/OrbStack`：115Gi 总量，86Gi 已用，29Gi 可用，75%

起始 `df -h`（OrbStack Linux `ubuntu`，arm64）：
- `/`（`/dev/vdb1`，btrfs）：116G 总量，87G 已用，30G 可用，75%

依赖方式：按 `formal_math/verification/runner/README.md` 普通构建口径，在 OrbStack 原生文件系统（`/var/tmp/fm-pre-w4-l1-fm40b/NewChanlun/formal_math/.lake/packages`）从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `cp -a` 拷贝独占只读副本（保持只读权限，未从源码编译 Mathlib，也未触碰只读金源）。经 `realpath` 与符号链接核对，入口与 `mathlib` 均落在任务目录内，无外部回指链接。

## 冻结件校验

- 任务书 `pack/w4-stmts/briefs/L1-FM-40b.md`（提交 `4311bf6b09d994648ffc58a9137743ba7af731fa`）：SHA-256 `39d05d5d7854d023d273d8ea987a06afacdc2e314b2fe7731a012621be643b9b`（匹配）
- 冻结陈述 `pack/w4-stmts/Fm40bFrozen.lean`（提交 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963`）：SHA-256 `ac9c27fc5cbfc328e6c3e4ac70da259d5c348f229c32462c9d82ffd4da335a5b`（匹配）
- 冻结判例 `pack/w4-stmts/Fm40bWitnesses.lean`（提交 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963`）：SHA-256 `3f086c158e0e5cbc79187f4330d9077a1db7ccacedf485dada8873be1901f7a4`（匹配）

## 统计

- 冻结陈述：60/60 全部证出，无 `sorry`，无未证出项
- 冻结判例：23/23 原样入库并随证明文件全部编过（SHA-256 与冻结件逐字节一致）
- 公开声明与辅助定义核验：全部 12 项辅助定义体、60 条定理名字/绑定元/类型与冻结件逐条一致，无额外公开声明
- 公理核验：全部 60 条定理与 23 条判例经 `#print axioms` 仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`），无 `sorryAx` 或自定义公理
- 入库文件行数：
  - `formal_math/Chan/Proofs/StructImpulseBasics.lean`：950 行
  - `formal_math/ChanTest/StructImpulseWitnesses.lean`：277 行

## 逐条结果表

| 编号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|---|---|---:|---:|
| 1 | `readSamples_nil` | 已证 | 1 | 1 |
| 2 | `readSamples_endpointDiff_eq` | 已证 | 1 | 1 |
| 3 | `readSamples_posVar_cons` | 已证 | 2 | 1 |
| 4 | `readSamples_endpointDiff_cons` | 已证 | 2 | 1 |
| 5 | `readSamples_posVar_nonneg` | 已证 | 7 | 1 |
| 6 | `readSamples_endpointDiff_le_posVar` | 已证 | 7 | 1 |
| 7 | `readSamples_split` | 已证 | 12 | 1 |
| 8 | `readSamples_snoc_endpointDiff` | 已证 | 2 | 1 |
| 9 | `readSamples_snoc_posVar` | 已证 | 8 | 1 |
| 10 | `readSamples_shift` | 已证 | 11 | 1 |
| 11 | `readSamples_scale` | 已证 | 18 | 2 |
| 12 | `readSamples_endpointDiff_linear` | 已证 | 13 | 1 |
| 13 | `readSamples_posVar_subadditive` | 已证 | 21 | 1 |
| 14 | `readSamples_posVar_ge_sample` | 已证 | 15 | 1 |
| 15 | `readSamples_posVar_of_monotone` | 已证 | 7 | 1 |
| 16 | `readSamples_posVar_of_antitone` | 已证 | 7 | 1 |
| 17 | `readSamples_posVar_of_unimodal` | 已证 | 11 | 1 |
| 18 | `segSlope_mul_elapsed` | 已证 | 4 | 1 |
| 19 | `segSlope_pos_iff` | 已证 | 4 | 2 |
| 20 | `segSlope_eq_seg_prices` | 已证 | 2 | 1 |
| 21 | `speedAlong_down` | 已证 | 1 | 1 |
| 22 | `speedAlong_flip` | 已证 | 1 | 1 |
| 23 | `speedAlong_linear` | 已证 | 3 | 1 |
| 24 | `impulseIn_eq_readSamples` | 已证 | 1 | 1 |
| 25 | `impulseZero_eq_readSamples` | 已证 | 1 | 1 |
| 26 | `impulsePre_eq_impulseZero` | 已证 | 1 | 1 |
| 27 | `impulseIn_endpointDiff` | 已证 | 3 | 1 |
| 28 | `impulsePre_endpointDiff` | 已证 | 3 | 1 |
| 29 | `impulseZero_endpointDiff` | 已证 | 3 | 1 |
| 30 | `impulseZero_endpointDiff_eq_in_add` | 已证 | 2 | 1 |
| 31 | `impulseZero_posVar_eq_in_add` | 已证 | 3 | 1 |
| 32 | `impulseIn_single` | 已证 | 1 | 1 |
| 33 | `impulseZero_single_endpointDiff` | 已证 | 1 | 1 |
| 34 | `impulseFromRest_terminalSpeed` | 已证 | 1 | 1 |
| 35 | `impulseFromRest_positiveVariation` | 已证 | 1 | 1 |
| 36 | `isConcat_adjacent` | 已证 | 3 | 1 |
| 37 | `impulseIn_concat` | 已证 | 4 | 1 |
| 38 | `impulseZero_concat` | 已证 | 7 | 1 |
| 39 | `impulsePre_concat` | 已证 | 2 | 1 |
| 40 | `endpoint_trilemma` | 已证 | 5 | 1 |
| 41 | `cutAdditive_all_singles_zero` | 已证 | 4 | 1 |
| 42 | `single_scopes_agree_on_local` | 已证 | 6 | 1 |
| 43 | `inside_profile` | 已证 | 19 | 2 |
| 44 | `sumSingles_profile` | 已证 | 13 | 1 |
| 45 | `incoming_profile` | 已证 | 30 | 1 |
| 46 | `fixed_rest_profile` | 已证 | 28 | 1 |
| 47 | `compensated_profile` | 已证 | 18 | 1 |
| 48 | `incoming_at_first` | 已证 | 7 | 1 |
| 49 | `incoming_same_value_iff` | 已证 | 7 | 1 |
| 50 | `additive_determined_by_singles` | 已证 | 4 | 1 |
| 51 | `speed_sum_additive` | 已证 | 4 | 2 |
| 52 | `fromRest_positiveVariation_nonneg` | 已证 | 2 | 1 |
| 53 | `fromRest_terminal_le_positiveVariation` | 已证 | 4 | 1 |
| 54 | `fromRest_peak_le_positiveVariation` | 已证 | 5 | 1 |
| 55 | `fromRest_positiveVariation_of_unimodal` | 已证 | 2 | 1 |
| 56 | `fromRest_positiveVariation_eq_peak_of_unimodal` | 已证 | 17 | 2 |
| 57 | `impulseZero_endpointDiff_linear` | 已证 | 4 | 2 |
| 58 | `impulseIn_endpointDiff_linear` | 已证 | 16 | 2 |
| 59 | `impulsePre_endpointDiff_linear` | 已证 | 6 | 1 |
| 60 | `impulseZero_posVar_linear_on_common_branch` | 已证 | 6 | 2 |

## 不可证报告

无（60/60 全部证出）。

## 全包构建与交付

- 全包 `LEAN_NUM_THREADS=4 lake build --wfail` 退出码：`0`（`Build completed successfully (3858 jobs).`，耗时 1 分 42 秒，未触发 Mathlib 源码编译）
- 推送分支：`proof/fm-w4-fm40b-struct-impulse`
- 头提交：`013da325dde307d95922650ec65ca5b0b4db043c`
- 基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`
- 收尾已清理 OrbStack 任务目录内独占依赖副本 `/var/tmp/fm-pre-w4-l1-fm40b/NewChanlun/formal_math/.lake/packages`，未改动只读金源与共享主检出。

