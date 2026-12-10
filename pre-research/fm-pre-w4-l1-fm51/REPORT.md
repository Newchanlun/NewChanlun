# FM-51（#2730）证明阶梯第一级交付报告

- 票号：#2730（仓库 `Newchanlun/NewChanlun`，FM-51，M19a 命名假设与条件定理）
- 任务书：`pack/w4-stmts` 提交 `37fb9d219747e274e70086ba8392649f31706857` 路径 `pack/w4-stmts/briefs/L1-FM-51.md`（SHA-256 `0ffeac38ab6cd1e72a038376d7407a48d6c17d412f570783a5ee6f0f8956f150`，核对一致）
- 冻结件（`pack/w4-stmts` 提交 `b54e5af08020c97c03160f9c89a86e7c153a2448`）：
  - `pack/w4-stmts/Fm51Frozen.lean`（SHA-256 `da0a27978c00d91d239e0e4b61e9f5137064fad6ec3e077c0dead423a6806e9f`，核对一致）入库为 `formal_math/Chan/Proofs/HypothesesBasics.lean`
  - `pack/w4-stmts/Fm51Witnesses.lean`（SHA-256 `9b6e47193fff434b48e40003c8f4b92d00017e86aec4bcd85ad62ae4d65c12fc`，核对一致）原样入库为 `formal_math/ChanTest/HypothesesWitnesses.lean`（零改动）
- 基线提交：`be33c71054fd4473c18ef4f9968ebc760bcebbd5`
- 分支：`proof/fm-w4-fm51`
- 头提交：`948cc4d55fc424f51091623efa83a1d12dc5ea5c`
- 依赖方式：宿主机磁盘仅余 11Gi、OrbStack 根分区余 18G，按任务书将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 通过 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载到 `/var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages`（收尾已卸载并核对无残留挂载点后删除工作目录）。
- 证明统计：27 条待证定理全部证出（27/27），22 条见证全部内核通过（22/22），全部 49 条声明 `#print axioms` 仅依赖 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零 `native_decide`、零新增公开声明。

## 逐条结果表

| # | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|---|---|---:|---:|
| 1 | `exists_efficient_nonIdentical_market_for_path` | 证出 | 31 | 1 |
| 2 | `exists_efficient_identical_market_for_path` | 证出 | 22 | 1 |
| 3 | `efficientPriceMarket_exists_value` | 证出 | 2 | 1 |
| 4 | `livenessHyp_posAffine_iff` | 证出 | 13 | 1 |
| 5 | `inertiaHyp_posAffine_iff` | 证出 | 17 | 1 |
| 6 | `exhaustionHyp_posScale_iff` | 证出 | 29 | 1 |
| 7 | `exhaustionHyp_residual_posAffine_iff` | 证出 | 12 | 1 |
| 8 | `pullbackHyp_posAffine_iff` | 证出 | 23 | 1 |
| 9 | `linearPullbackHyp_posAffine_iff` | 证出 | 41 | 1 |
| 10 | `symUnimodalBarGroupHyp_posScale_iff` | 证出 | 15 | 1 |
| 11 | `halfPeakArea_scale` | 证出 | 6 | 1 |
| 12 | `sum_eq_two_mul_halfPeakArea_of_reverse` | 证出 | 29 | 1 |
| 13 | `divReturnsToCenterHyp_posAffine_iff` | 证出 | 25 | 1 |
| 14 | `tradePrice_mapMarketAffine` | 证出 | 10 | 1 |
| 15 | `efficientPriceMarket_posAffine_iff` | 证出 | 8 | 1 |
| 16 | `nonIdenticalTrading_mapMarketAffine_iff` | 证出 | 13 | 1 |
| 17 | `crossing_in_quadratic_window` | 证出 | 36 | 1 |
| 18 | `crossingWindowBound_satisfies_quadratic` | 证出 | 21 | 1 |
| 19 | `crossing_in_closed_window` | 证出 | 9 | 1 |
| 20 | `core_hit_in_window_of_step_le_width` | 证出 | 33 | 1 |
| 21 | `core_hit_in_closed_window` | 证出 | 7 | 1 |
| 22 | `macd_dif_dea_le_at_top_of_inertia` | 证出 | 26 | 1 |
| 23 | `price_rises_of_dea_gt_of_inertia` | 证出 | 3 | 1 |
| 24 | `green_bar_before_top_of_dea_gt_of_inertia` | 证出 | 26 | 1 |
| 25 | `adversarial_extension_avoids_crossing` | 证出 | 22 | 1 |
| 26 | `adversarial_extension_refutes_divReturnsToCenterHyp` | 证出 | 17 | 1 |
| 27 | `adversarial_extension_fixed_inertia` | 证出 | 57 | 1 |

## 入库文件与行数

- `formal_math/Chan/Proofs/HypothesesBasics.lean`：1236 行（SHA-256 `652c4fce9cebac6453d9352d04a29095aa8ce96b967aa3282487190c81a11c58`）
- `formal_math/ChanTest/HypothesesWitnesses.lean`：926 行（SHA-256 `9b6e47193fff434b48e40003c8f4b92d00017e86aec4bcd85ad62ae4d65c12fc`，未改任何一行）

## 全包构建与推送核验

- 全包 `LEAN_NUM_THREADS=4 lake --offline build --wfail`：退出码 `0`（`Build completed successfully (4012 jobs).`）
- 已推送 `proof/fm-w4-fm51` 到 `origin`，远端头提交核验为 `948cc4d55fc424f51091623efa83a1d12dc5ea5c`
- 已卸载 `/var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages` 并确认无残留挂载点后删除 `/var/tmp/fm-pre-w4-l1-fm51`

