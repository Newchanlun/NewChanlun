# FM-32（#2670）证明阶梯第一级交付报告

## 摘要

* 票号：#2670（仓库 `Newchanlun/NewChanlun`，FM-32，M12 笔）
* 分支：`proof/fm-w4-fm32`（基线 `93e86d558563463f1765b880ae1eb91b454ee6b6`）
* 头提交：`aa36c1afe47d9aa81315b3fb8f581bdcf27ca685`
* 证出统计：38 条中证出 38 条，17 条见证通过 17 条
* 入库文件：
  * `formal_math/Chan/Proofs/PenBasics.lean`：4021 行
  * `formal_math/ChanTest/PenBasicsWitnesses.lean`：535 行（与冻结件 `Fm32Witnesses.lean` 逐字节一致，SHA-256 `d16a523bebf79527093fc5eb53a0c159cefa849c896c312ef2f59f87074da8c0`，未改动任何行）
* 依赖方式：只读挂载金源（`mount --bind` 加 `mount -o remount,ro,bind` 挂载 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 到 `formal_math/.lake/packages`），收尾已卸载并清理工作目录
* 全包构建：`LEAN_NUM_THREADS=4 lake build --wfail` 退出码 0（`Build completed successfully (3970 jobs)`）

## 提交清单（按时间逆序）

1. `aa36c1afe47d9aa81315b3fb8f581bdcf27ca685`：`proof(formal_math): #2670 入库 FM-32 见证文件与证明收尾`
2. `cf393e3dd7fd834295828367b59b71c7497ce428`：`证明 FM-32 第五组定理（38/38）：前缀不稳定性与全部无界延迟定理`
3. `de2170835afc39ca1fe44f017e7feb890984f12b`：`证明 FM-32 第四组定理（23/38）：任意延迟后已落定笔抹除见证族`
4. `662208eff1f643288cd3a64430942b46748bb958`：`proof(formal_math): #2670 全相邻成笔子类前缀稳定、延迟 1 与端窗定理（21/38）`
5. `df89dc4ad0b011c3d7792153b88405526afc4fb2`：`proof(formal_math): #2670 单根 K 线不可判定笔端点（10/38）`
6. `e13a1910e6b9635158914a2ea1678e832b80c115`：`proof(formal_math): #2670 笔的分型边沿、三规则单向包含与最小长度下界（7/38）`

## 逐条结果表

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|---|---|---:|---:|
| 1 | `fm32_merged_dropLast_not_prefix_stable` | 证出 | 10 | 第 1 轮 |
| 2 | `fm32_raw_dropLast_not_prefix_stable` | 证出 | 9 | 第 1 轮 |
| 3 | `fm32_merged_allAdj_append_prefix` | 证出 | 12 | 第 1 轮 |
| 4 | `fm32_raw_allAdj_dropLast_append_prefix` | 证出 | 46 | 第 1 轮 |
| 5 | `fm32_raw_settled_allAdj_append_prefix` | 证出 | 10 | 第 1 轮 |
| 6 | `fm32_disjoint_validPenPair_crosses_fractalEdge` | 证出 | 17 | 第 1 轮 |
| 7 | `fm32_validPenPair_crosses_right_wing` | 证出 | 37 | 第 1 轮 |
| 8 | `fm32_validPenPair_sixBar_imp_new` | 证出 | 4 | 第 1 轮 |
| 9 | `fm32_validPenPair_old_imp_new_normalized` | 证出 | 26 | 第 1 轮 |
| 10 | `fm32_parsePens_eq_nil_of_merged_len_le_five` | 证出 | 9 | 第 1 轮 |
| 11 | `fm32_old_new_eq_of_raw_len_le_six` | 证出 | 13 | 第 1 轮 |
| 12 | `fm32_sixBar_eq_nil_of_raw_len_le_seven` | 证出 | 1 | 第 1 轮 |
| 13 | `fm32_no_single_merged_bar_pivot_decider` | 证出 | 47 | 第 1 轮 |
| 14 | `fm32_no_single_raw_bar_pivot_decider` | 证出 | 56 | 第 1 轮 |
| 15 | `fm32_no_single_merged_bar_pen_endpoint_decider` | 证出 | 368 | 第 2 轮 |
| 16 | `fm32_merged_penAt_unbounded` | 证出 | 12 | 第 1 轮 |
| 17 | `fm32_merged_settledPenAt_unbounded` | 证出 | 13 | 第 1 轮 |
| 18 | `fm32_raw_penAt_unbounded` | 证出 | 12 | 第 1 轮 |
| 19 | `fm32_raw_settledPenAt_unbounded` | 证出 | 13 | 第 1 轮 |
| 20 | `fm32_merged_penCount_unbounded` | 证出 | 9 | 第 1 轮 |
| 21 | `fm32_merged_settledPenCountUpTo_unbounded` | 证出 | 18 | 第 1 轮 |
| 22 | `fm32_raw_penCount_unbounded` | 证出 | 9 | 第 1 轮 |
| 23 | `fm32_raw_settledPenCountUpToEnd_unbounded` | 证出 | 19 | 第 1 轮 |
| 24 | `fm32_merged_settledPenEndingAt_unbounded` | 证出 | 8 | 第 1 轮 |
| 25 | `fm32_merged_settledPenStartingAt_unbounded` | 证出 | 30 | 第 1 轮 |
| 26 | `fm32_merged_hasPivotAt_unbounded` | 证出 | 6 | 第 1 轮 |
| 27 | `fm32_raw_settledPenEndingAtEnd_unbounded` | 证出 | 8 | 第 1 轮 |
| 28 | `fm32_raw_hasPivotAtEnd_unbounded` | 证出 | 6 | 第 1 轮 |
| 29 | `fm32_merged_allAdj_penEndingAt_causal_one` | 证出 | 13 | 第 1 轮 |
| 30 | `fm32_merged_allAdj_penCountUpTo_causal_one` | 证出 | 14 | 第 1 轮 |
| 31 | `fm32_merged_allAdj_hasPivotAt_causal_one` | 证出 | 14 | 第 1 轮 |
| 32 | `fm32_raw_allAdj_settledPenAtRightEnd_causal_one` | 证出 | 9 | 第 1 轮 |
| 33 | `fm32_raw_allAdj_penCountUpToEnd_causal_one` | 证出 | 89 | 第 1 轮 |
| 34 | `fm32_raw_allAdj_hasPivotAtEnd_causal_one` | 证出 | 15 | 第 1 轮 |
| 35 | `fm32_merged_allAdj_penAt_end_window` | 证出 | 54 | 第 1 轮 |
| 36 | `fm32_raw_settled_allAdj_penAt_end_window` | 证出 | 59 | 第 1 轮 |
| 37 | `fm32_merged_settled_pen_erased_after_delay` | 证出 | 4 | 第 1 轮 |
| 38 | `fm32_raw_settled_pen_erased_after_delay` | 证出 | 85 | 第 1 轮 |

## 不可证报告

无（全部 38 条均已证出）。
