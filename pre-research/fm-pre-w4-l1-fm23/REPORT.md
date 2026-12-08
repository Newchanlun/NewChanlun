# FM-23（#2668）证明阶梯第一级报告

- 票号：Newchanlun/NewChanlun#2668（FM-23，M8 同级别与不设上限对照实例）
- 基线提交：`93e86d558563463f1765b880ae1eb91b454ee6b6`
- 冻结件提交：`24c03e462bca4271d85e1e2ec58913c28a6e3388`（`pack/w4-stmts`）
  - `Fm23Frozen.lean` SHA-256：`3848319147d38f7509659808232d33b2b4d97feca168456defa9cf30439a5379`
  - `Fm23Witnesses.lean` SHA-256：`8caef78b456fe7be914604bb50f5c280b7ed7d48603dae5dbb0fdc28de640f2f`
- 工作分支：`proof/fm-w4-fm23`
- 头提交：`ee6579dd3e64562c660df07f5156314722d34bf3`
- 工具链：Lean 4.36.0（OrbStack Ubuntu arm64），依赖方式为只读 bind 挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（`mount --bind` 加 `mount -o remount,ro,bind`，未拷贝副本，收尾已卸载）

## 统计汇总

- 冻结陈述：25 条中证出 25 条（0 条未证出）
- 冻结见证：11 条中通过 11 条（`formal_math/ChanTest/SameLevelNoCapWitnesses.lean` 未改动任何一行，SHA-256 与冻结件一致）
- 入库文件行数：
  - `formal_math/Chan/Proofs/SameLevelNoCapBasics.lean`：2285 行
  - `formal_math/ChanTest/SameLevelNoCapWitnesses.lean`：316 行
- 公理核验：全部 25 条定理与 11 条见证仅依赖 Lean 标准公理（`propext`、`Classical.choice`、`Quot.sound`），不含 `sorryAx`、`Lean.ofReduceBool` 或 `Lean.trustCompiler`。
- 全包 `lake build --wfail`：退出码 0（3970 jobs，全部构建通过，日志见 `logs/lake_build_all.log`）。

## 逐条结果表

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|---|---|---:|---:|
| 1 | `sameLevel_zero_carryBounded3` | 证出 | 23 | 第 1 轮 |
| 2 | `sameLevel_carryBounded` | 证出 | 32 | 第 1 轮 |
| 3 | `sameLevel_succ_nocap_not_carryBounded` | 证出 | 11 | 第 1 轮 |
| 4 | `nocap_not_carryBounded` | 证出 | 5 | 第 1 轮 |
| 5 | `nocap_not_blockLengthBounded` | 证出 | 11 | 第 1 轮 |
| 6 | `nocap_allExtendInitialCore_ends_nil` | 证出 | 15 | 第 1 轮 |
| 7 | `nocap_allExtendInitialCore_unique_empty_tower` | 证出 | 2 | 第 1 轮 |
| 8 | `nocap_oscAltSeq_never_upgrades` | 证出 | 43 | 第 1 轮 |
| 9 | `three_rules_no_separation_len_le_four` | 证出 | 106 | 第 1 轮 |
| 10 | `three_rules_no_zigzag_separation_len_le_five` | 证出 | 307 | 第 1 轮 |
| 11 | `three_rules_no_all_nonempty_separation_len_le_six` | 证出 | 1 | 第 1 轮 |
| 12 | `sameLevel_zero_unseeded_head_local_empty` | 证出 | 2 | 第 1 轮 |
| 13 | `sameLevel_zero_unseeded_head_with_later_seed_no_legacy` | 证出 | 21 | 第 1 轮 |
| 14 | `nocap_rank_none_of_len_le_four` | 证出 | 1 | 第 1 轮 |
| 15 | `nocap_empty_canonical_of_len_le_four` | 证出 | 5 | 第 1 轮 |
| 16 | `nocap_depthShiftRank` | 证出 | 2 | 第 1 轮 |
| 17 | `nocap_depthShiftAgreement` | 证出 | 2 | 第 1 轮 |
| 18 | `sameLevel_unshifted_not_depthShiftRank` | 证出 | 21 | 第 1 轮 |
| 19 | `sameLevel_shifted_depthShiftRank_of_lt` | 证出 | 13 | 第 1 轮 |
| 20 | `sameLevel_shifted_depthShiftRank` | 证出 | 2 | 第 1 轮 |
| 21 | `sameLevel_shifted_depthShiftAgreement` | 证出 | 13 | 第 1 轮 |
| 22 | `sameLevel_shifted_to_zero_depthShiftAgreement` | 证出 | 9 | 第 1 轮 |
| 23 | `sameLevel_shifted_nocap_depthShiftRank` | 证出 | 1 | 第 1 轮 |
| 24 | `sameLevel_shifted_carry_depthShiftRank` | 证出 | 2 | 第 1 轮 |
| 25 | `sameLevel_past_target_depthShiftAgreement` | 证出 | 5 | 第 1 轮 |

## 留存文件

- `scripts/verify_frozen_match.py` 与 `logs/verify_frozen_match.log`
- `scripts/check_axioms.lean` 与 `logs/axioms.log`
- `logs/lake_build_all.log`
