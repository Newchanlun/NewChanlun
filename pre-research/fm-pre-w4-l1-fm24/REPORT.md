# FM-24（#2695）证明阶梯第一级报告

## 一、环境与磁盘预检

宿主机 macOS `df -h` 关键卷：
- `/System/Volumes/Data`：总 926Gi，已用 824Gi，可用 58Gi（94%）
- `/Volumes/AgentStorage`：总 931Gi，已用 910Gi，可用 21Gi（98%）
- `/Users/silencehan/OrbStack`：总 112Gi，已用 58Gi，可用 55Gi（52%）

OrbStack Linux（`ubuntu`，Lean 4.36.0，`Lake 5.0.0`）`df -h` 关键卷：
- `/`（`/dev/vdb1`）：总 113G，已用 58G，可用 55G（52%）
- `/tmp`（`tmpfs`）：总 13G，已用 144K，可用 13G（1%）

依赖方式：把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（Orb 内路径 `/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`）以 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载到本任务克隆的 `formal_math/.lake/packages`，未拷副本，未写入金源，未重编 Mathlib，收尾前已卸载并核验无残留挂载点。

## 二、冻结件与基线核验

- 任务书：`pack/w4-stmts/briefs/L1-FM-24.md`（提交 `03a5e2b89af223bf06f47d0fbb8b34e8c9b6e336`），SHA-256 `f19c574868bf567bdec7a352ae4954c85c3e3f2228c64addd306fbbc5f8aea1e` 核对一致。
- `pack/w4-stmts/Fm24Frozen.lean`（提交 `64eb0679f80fed4f3a47ba3c45c7d5f029aa8c86`），SHA-256 `9a623006ce01a82e9e1c336a449df33593799b069044b2f3e8338da8d6006a73` 核对一致。
- `pack/w4-stmts/Fm24Witnesses.lean`（提交 `64eb0679f80fed4f3a47ba3c45c7d5f029aa8c86`），SHA-256 `8667e7da06962026ea25c4029c898526286203cba37ba51782d111ec835582e2` 核对一致。
- 主干基线：`df15b54b2ff28dc41614e80c141cd0f662aa8b10`。
- 工作分支：`proof/fm-w4-fm24`，头提交 `7e76c397ad2db5cf638b771a174082d777495d30`。
- 两个入库文件：
  - `formal_math/Chan/Proofs/TrendTypeBasics.lean`：896 行（SHA-256 `7811e688894ae65f9b59ecd30f7e2664c4b1063432e18c8664abf7e7af71662c`），5 个公开辅助定义与 25 条公开定理均与冻结件逐字一致，无额外公开声明，零 `sorry`，零禁用构造。
  - `formal_math/ChanTest/TrendTypeWitnesses.lean`：419 行（SHA-256 `8667e7da06962026ea25c4029c898526286203cba37ba51782d111ec835582e2`），与冻结件逐字节一致，未改任何一行。

## 三、25 条定理证明结果

统计：25 条定理全部证出（25/25），17 条见证全部通过（17/17）；所有 25 条定理与 17 条见证经 `#print axioms` 核验仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound` 的子集，无 `sorryAx`）。

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---|---|---|---|---|
| 1 | `classifyTrend_eq_consolidation_iff` | 证出 | 9 | 1 |
| 2 | `classifyTrend_eq_uptrend_iff` | 证出 | 15 | 1 |
| 3 | `classifyTrend_eq_downtrend_iff` | 证出 | 21 | 1 |
| 4 | `classifyTrend_isSome_iff` | 证出 | 11 | 1 |
| 5 | `classifyTrend_eq_none_iff` | 证出 | 16 | 1 |
| 6 | `classifyTrend_eq_none_of_adjacent_overlaps` | 证出 | 8 | 1 |
| 7 | `classifyTrend_eq_none_of_mixed_direction` | 证出 | 11 | 1 |
| 8 | `trendKind_clauses_pairwise_disjoint` | 证出 | 22 | 1 |
| 9 | `classifyTrend_existsUnique_of_isSome` | 证出 | 3 | 1 |
| 10 | `classifyTrend_trichotomy_of_isSome` | 证出 | 3 | 1 |
| 11 | `trend_len_ge_six` | 证出 | 19 | 1 |
| 12 | `trend_len_ge_seven_of_zigzag` | 证出 | 49 | 1 |
| 13 | `trendFormingProspect_atCut_ge_six` | 证出 | 22 | 1 |
| 14 | `trendKind_dual_dual` | 证出 | 1 | 1 |
| 15 | `classifyTrend_dual_of_centers` | 证出 | 47 | 1 |
| 16 | `classifyTrend_finishedDual` | 证出 | 1 | 1 |
| 17 | `classifyTrend_finishedDual_uptrend_iff` | 证出 | 4 | 1 |
| 18 | `classifyTrend_finishedDual_downtrend_iff` | 证出 | 4 | 1 |
| 19 | `trendFormingProspect_dual` | 证出 | 54 | 1 |
| 20 | `finished_decomp_exists_iff` | 证出 | 15 | 1 |
| 21 | `classifyTrend_isSome_imp_len_ge_three` | 证出 | 8 | 1 |
| 22 | `next_classified_block_exists_of_canSeed` | 证出 | 10 | 1 |
| 23 | `three_segs_canSeed_iff_of_adjacent_overlaps` | 证出 | 19 | 1 |
| 24 | `three_consecutive_blocks_higher_center_iff_of_zigzag` | 证出 | 4 | 1 |
| 25 | `classifyTrend_eq_none_of_adjacent_expandsWith` | 证出 | 7 | 1 |

不可证报告：无（25 条全部证出）。

## 四、全包构建、推送与提交列表

- 全包 `lake build --wfail`（`LEAN_NUM_THREADS=4`）：退出码 `0`（`Build completed successfully (3988 jobs).`，零告警）。
- 远端推送：`proof/fm-w4-fm24` 已推至 `origin`，远端头提交核对为 `7e76c397ad2db5cf638b771a174082d777495d30`。未开 PR，未合入，未评论或改动任何 issue 与 PR。
- 清理核验：已卸载 `/var/tmp/fm-pre-w4-l1-fm24/NewChanlun/formal_math/.lake/packages` 只读 bind 挂载，经 `mount` 与 `findmnt -R` 确认无残留挂载点后删除 `/var/tmp/fm-pre-w4-l1-fm24`。共享主检出 `/Users/silencehan/Projects/NewChanlun` 与只读金源均未改动。

本分支全部 26 个提交（自基线 `df15b54b2ff28dc41614e80c141cd0f662aa8b10` 起按顺序）：

1. `fab42c91bcae51451e50a30555460bc0461f76a3` `proof(formal_math): #2695 入库 M9 走势类型 17 条冻结见证`
2. `4fb661def5658be9f9c924877fb453cf6280688f` `proof(formal_math): #2695 证明 classifyTrend_eq_consolidation_iff`
3. `b984f14bd0301565810c87eb26e89b77d63ea7e2` `proof(formal_math): #2695 证明 classifyTrend_eq_uptrend_iff`
4. `b304f2a2783daae0e33faff0e90746b8042623dc` `proof(formal_math): #2695 证明 classifyTrend_eq_downtrend_iff`
5. `12e259baacf5b722e51ed0ad5ec1d0c0a6875e4a` `proof(formal_math): #2695 证明 classifyTrend_isSome_iff`
6. `22f9bf52e111fcaf9b7473d9e7dc582b9cde06bb` `proof(formal_math): #2695 证明 classifyTrend_eq_none_iff`
7. `a1ab0022f1f7f363549f76659c361463f1789a35` `proof(formal_math): #2695 证明 classifyTrend_eq_none_of_adjacent_overlaps`
8. `5f0a6db2226d74b9933e75a5bda0181a5652df7b` `proof(formal_math): #2695 证明 classifyTrend_eq_none_of_mixed_direction`
9. `34c8e65c59ca7fdf847c4b7b17a2d12abc5d6205` `proof(formal_math): #2695 证明 trendKind_clauses_pairwise_disjoint`
10. `4e862a8d2ab8901486ce162f8b23537c831cf563` `proof(formal_math): #2695 证明 classifyTrend_existsUnique_of_isSome`
11. `3a997d32a91ad0b98d360a47007a4c1ea701704d` `proof(formal_math): #2695 证明 classifyTrend_trichotomy_of_isSome`
12. `b090ac0c1cee4aecf07982646253839b24599615` `proof(formal_math): #2695 证明 trend_len_ge_six`
13. `20258f71b304a9b0ac05208f07c663b13a1b4522` `proof(formal_math): #2695 证明 trend_len_ge_seven_of_zigzag`
14. `2d8446db4f99bf46ab567779940fb2e861ddd4e1` `proof(formal_math): #2695 证明 trendFormingProspect_atCut_ge_six`
15. `cbb3b5587002467f8aed5609a75717f4b6be015b` `proof(formal_math): #2695 证明 trendKind_dual_dual`
16. `c1d2c8cb883090216653317e127c540f305e52a5` `proof(formal_math): #2695 证明 classifyTrend_dual_of_centers`
17. `16f05b2fed3deb3d8b7a374a8bb064dfd2c86a72` `proof(formal_math): #2695 证明 classifyTrend_finishedDual`
18. `6fa44d163dd7f612f4070593306d89b802b864a7` `proof(formal_math): #2695 证明 classifyTrend_finishedDual_uptrend_iff`
19. `aef0e9a268e540f8d9f018d3f2a58fb4d4ea0a90` `proof(formal_math): #2695 证明 classifyTrend_finishedDual_downtrend_iff`
20. `b2d0fbfe78f1bb8b7dd830235860e6ec080fb143` `proof(formal_math): #2695 证明 trendFormingProspect_dual`
21. `e978a60c34423df14444438bdf72e76625d61113` `proof(formal_math): #2695 证明 finished_decomp_exists_iff`
22. `cc1cc333451ab7e2c42c9815677d29649fb6628d` `proof(formal_math): #2695 证明 classifyTrend_isSome_imp_len_ge_three`
23. `23f34a7008c32e3398a872d42de24b41f243b200` `proof(formal_math): #2695 证明 next_classified_block_exists_of_canSeed`
24. `ae74246fd907788208336171cff887b3034b0525` `proof(formal_math): #2695 证明 three_segs_canSeed_iff_of_adjacent_overlaps`
25. `098a28562ce0b0c7cceeb6a6ca220ed1c47619e5` `proof(formal_math): #2695 证明 three_consecutive_blocks_higher_center_iff_of_zigzag`
26. `7e76c397ad2db5cf638b771a174082d777495d30` `proof(formal_math): #2695 证明 classifyTrend_eq_none_of_adjacent_expandsWith`
