# FM-50（#2669）证明阶梯第一级报告

* 仓库：`Newchanlun/NewChanlun`
* 票号：#2669（FM-50，M18 无限走势与可观测性）
* 基线提交：`93e86d558563463f1765b880ae1eb91b454ee6b6`
* 分支：`proof/fm-w4-fm50`
* 冻结件提交：`d2137442d7ad998fcd0f79b53a0c2780afd81396`（`pack/w4-stmts`）
* 依赖方式：OrbStack `ubuntu` arm64，Lean 4.36.0，只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（`mount --bind` 加 `mount -o remount,ro,bind` 至 `/var/tmp/fm-pre-w4-l1-fm50/formal_math/.lake/packages`），未写金源，未从源码编译 Mathlib。
* 入库文件：
  * `formal_math/Chan/Proofs/LivenessBasics.lean`：557 行，27 条公开定理全部证完，0 `sorry`，0 禁用构造，签名与文档串逐字匹配冻结件。
  * `formal_math/ChanTest/LivenessWitnesses.lean`：748 行，13 条公开见证全部通过，与冻结件 `Fm50Witnesses.lean` 逐字节一致，未改任何一行。

## 逐条证明统计

27 条定理证出 27 条，13 条见证通过 13 条，未证出 0 条。

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 | 提交 SHA |
|---:|---|---|---:|---:|---|
| 1 | `prefixOf_length` | 已证 | 1 | 1 | `8a31345af7a353a196d4bcf803c2983639e8932c` |
| 2 | `prefixOf_eq_iff` | 已证 | 10 | 1 | `6b5e3c56a32cc8de47b09b67b3e0831facf38c06` |
| 3 | `prefixOf_isPrefix_of_le` | 已证 | 13 | 1 | `249254055f51ec3e545f3b5bccb611902173f17c` |
| 4 | `prefixOf_eq_of_le` | 已证 | 3 | 1 | `47a02ceefc8fde45af40bfb25c8ef02fc98d0e4d` |
| 5 | `prefixObservable_true` | 已证 | 2 | 1 | `1b67852de2a205d1d4533452b9afb25b3549783b` |
| 6 | `prefixObservable_false` | 已证 | 2 | 1 | `aff993ffaf47fae90953847f9b7a1f57e9142d76` |
| 7 | `prefixObservable_and` | 已证 | 6 | 1 | `b05d7ea2a7f99308891e540ed6889b27f012deec` |
| 8 | `prefixObservable_or` | 已证 | 6 | 1 | `5d48959d7ddbd94c9cbe69dbd9155f4de9848dd6` |
| 9 | `prefixObservable_iExists` | 已证 | 3 | 1 | `9ba515ceb50c8523eb8e5f35155ee7e9be08f78f` |
| 10 | `prefixObservable_exists_prefixPred` | 已证 | 4 | 1 | `f00c8254028f643acf02f0bf2486c0e0a0a43e94` |
| 11 | `prefixObservable_iff_exists_prefixPred` | 已证 | 15 | 1 | `d49b22f5dadb110edb0ac7b3b00132df9c433c6b` |
| 12 | `prefixObservable_confirmed_value` | 已证 | 1 | 1 | `8af49f41b5f27519724ff9209c0d9ad52b6f4475` |
| 13 | `eventuallyStable_iff_exists_tail` | 已证 | 3 | 1 | `7be8d5c530d57e45b9ba0ec90bdced2bd2c1056b` |
| 14 | `eventuallyStable_iff_limitStable` | 已证 | 7 | 1 | `718e26d88cc6bab802d7cdbbde0747eee889eaa7` |
| 15 | `eventuallyStable_of_confirmed_prefix` | 已证 | 5 | 1 | `b5ad9c9a05876d49a76cd3d2f0885b774b5676bb` |
| 16 | `eventuallyStable_of_delayedCausal` | 已证 | 8 | 1 | `acecf9abd5fc0758dce1542101ccb6d8305e100a` |
| 17 | `eventuallyStable_comp` | 已证 | 3 | 1 | `b02d1e13db32af7d0b5542b38bd4efb069bcdb84` |
| 18 | `eventuallyStable_const` | 已证 | 2 | 1 | `ecf0f3ae326df976b3905374727f072af3c2405e` |
| 19 | `decompExistsSpec_all_rules` | 已证 | 56 | 2 | `7ea396e00beb573394c91f58c1874f4100477a14` |
| 20 | `weakSafety_of_unbounded_of_immediate_registration` | 已证 | 22 | 1 | `9157bab25516c29aeea5a875da4e51c400f078d2` |
| 21 | `boundedTerminationSpec_mono_bound` | 已证 | 3 | 1 | `3ff1769e8e39a8c7651fe7c872199c8a0e6766a6` |
| 22 | `boundedTerminationPerLayer_mono_bound` | 已证 | 3 | 1 | `975d42cdd80f467acde590135948ff0ccaa98f36` |
| 23 | `exists_uniform_iff_exists_bounded_perLayer` | 已证 | 6 | 1 | `784428c0f7da75eae0f40e6da81f79792e97a564` |
| 24 | `not_boundedTerminationSpec_zero` | 已证 | 4 | 1 | `ecf72854f95c0a1d918846e5f8b44b54d213ab2f` |
| 25 | `not_uniform_boundedTermination_of_minThree_tower` | 已证 | 10 | 1 | `dc1e41e3597def8ee25763412a01de293cc6d960` |
| 26 | `three_pow_le_add_perLayer_of_minThree_tower` | 已证 | 2 | 1 | `f46c73e9eedfd6549f8e3423679dbd87b0726f31` |
| 27 | `three_pow_rows_le` | 已证 | 1 | 1 | `e6aec7fe47fb346b0b40f7c0ca2bcf5114ca11de` |
| 见证 | `ChanTest.LivenessWitnesses`（13 条见证） | 全部通过 | 0 改动 | 1 | `f5a1dcc997bfe05f1681ba9feca6a61c9f817596` |

## 全包编译与公理核验

* 全包 `lake build --wfail`（`LEAN_NUM_THREADS=4`）：退出码 `0`（3970 jobs，用时 1m39s，日志 `logs/full_build.log`）。
* 公理核验（`logs/axioms.log`）：27 条公开定理与 13 条公开见证均仅依赖 Lean 标准公理子集（`propext`、`Classical.choice`、`Quot.sound`），无 `sorryAx`。
* 头提交：`f5a1dcc997bfe05f1681ba9feca6a61c9f817596`
