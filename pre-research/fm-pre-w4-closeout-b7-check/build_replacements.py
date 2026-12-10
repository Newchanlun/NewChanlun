import json
from pathlib import Path

root = Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-b7-check')
draft = (root / 'draft-2730.md').read_text()
lines = draft.splitlines()

def line_with(prefix):
    matches = [line for line in lines if line.startswith(prefix)]
    assert len(matches) == 1, (prefix, len(matches))
    return matches[0]

replacements = []

def add(position, old, new):
    assert draft.count(old) == 1, (position, draft.count(old))
    replacements.append([position, old, new])

old_1 = line_with('1. **反例（内核见证）。**')
new_1 = '1. **反例（内核见证）。** 九个命名假设的满足、违反见证见第 7 项表。本票补：`ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat`（手给两参与者市场 `asyncTwoPartyMarket` 满足）；`ChanTest.HypothesesWitnesses.wit_inertiaHyp_violated`（手给 `t ↦ t^2` 违反 `InertiaHyp _ 1`，`t ↦ t^3` 对任意 `cap` 违反）；`ChanTest.HypothesesWitnesses.wit_symUnimodalBarGroupHyp_violated_and_odd_sat`（手给 `[]`、`[1, 2]`、`[-1]`、`[2, 1, 2]` 违反，奇长 `[1, 2, 1]` 满足）；`ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated`（同一市场对恒零估值违反）；`ChanTest.HypothesesWitnesses.wit_linearPullbackHyp_violated_all_params`（手给核 `[0, 1]` 与零回复场对任意 `κ`、`slack` 违反）；`ChanTest.HypothesesWitnesses.wit_dynamicsHypBundle_sat`（`ChanTest.DynamicsCrossingWitnesses.consolActiveAgreement` 与手给 `[1, 2, 1]` 上五项联合满足）。'
add('第 1 项整段，压缩重复描述', old_1, new_1)

old_2 = line_with('2. **定理。**')
new_2 = '2. **定理。** 固定本票新造的 `Chan.Proofs.HypothesesBasics.lastTradeValue`（读前缀末时刻最后一笔成交价，空前缀或末时刻无成交取 0）时：`Chan.Proofs.HypothesesBasics.exists_efficient_nonIdentical_market_for_path` 对任一轨迹 `x` 给出 `m`，使 `tradePrice m = x`、`EfficientPriceMarket m lastTradeValue` 与 `NonIdenticalTrading m` 同立；`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` 给出同前两项但 `¬ NonIdenticalTrading m` 的市场。估值不固定时，`Chan.Proofs.HypothesesBasics.efficientPriceMarket_exists_value` 先给市场 `m`，再取估值 `value` 使 `EfficientPriceMarket m value`。'
add('第 2 项整段，压缩重复描述', old_2, new_2)

old_5a = line_with('5a. **反例（内核见证）。**')
new_5a = '5a. **反例（内核见证）。** 去衰竭：`ChanTest.HypothesesWitnesses.wit_drop_exhaustion_counterexample` 在手给 `ChanTest.DynamicsCrossingWitnesses.consolNoBudget` 上保留盘整与在线背驰、活性、惯性、`PullbackHyp`、`LinearPullbackHyp`（`κ = 1`、`slack = 0`）与柱组 `[1, 2, 1]`，任意预算不衰竭，`onset` 后不越沿。去回复：`ChanTest.HypothesesWitnesses.wit_drop_pullback_zero_field`（手给核 `[3, 5]`、零回复场、`t ↦ 6 + t`，惯性与预算 0 衰竭成立，任意强度不回复，不越沿）；`ChanTest.HypothesesWitnesses.wit_drop_pullback_full_model`（手给 `noPullMarket` 保留背驰、活性、惯性、预算 1 衰竭与柱组，任意强度不回复，不越沿且 `DivReturnsToCenterHyp` 对 `signalC` 不成立）；`ChanTest.HypothesesWitnesses.wit_linear_pullback_insufficient_for_crossing`（手给核 `[-1, 0]`、回复场 `p ↦ -p`、路径 `t ↦ (1/2)^t`，线性回复、惯性 `1/4` 与预算 `3/2` 衰竭成立，不越沿）。'
add('第 5a 项整段，压缩重复描述', old_5a, new_5a)

old_5b = '直接对 `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge` 陈述的去假设反例。'
new_5b = old_5b + '按全部形式前提字面验收，其余辅助前提也未系统覆盖，如 T3 的 `hK`、二次窗口的 `hquad`、纯组合落核的 `hcross` 与等变引理的 `0 < a`；均不算完成。'
add('第 5b 项末句，补全形式前提缺口', old_5b, new_5b)

old_6b = line_with('6b. **定理，附反例。**')
new_6b = '6b. **定理，附反例。** `Chan.Proofs.HypothesesBasics.adversarial_extension_avoids_crossing`：任一长 `onset + 1` 的前缀 `h`、锚定区间与方向，存在同前缀的 `x` 与 `cap`，满足惯性且 `onset` 后始终严格在离开侧核外；`Chan.Proofs.HypothesesBasics.adversarial_extension_refutes_divReturnsToCenterHyp`：当前前缀的 `divNow` 与最近枢配准成立时，给出同前缀的 `x` 与 `cap`，替换 `s` 的价格与惯性上界后 `DivReturnsToCenterHyp` 不成立；`Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia`：`0 ≤ cap`、`1 ≤ onset`，`t + 2 ≤ onset` 处二阶差分绝对值不超过 `cap`，`onset` 严格在离开侧核外且末步速度不朝核内，则存在同前缀的 `x` 保惯性并始终严格在离开侧核外。反例 `ChanTest.HypothesesWitnesses.wit_fixed_inertia_needs_outward_velocity`：手给前缀 `[2, 1]` 的任一 `InertiaHyp x 0` 延拓都有 `x 2 ≤ 0`。'
add('第 6b 项整段，压缩重复描述', old_6b, new_6b)

add('第 6a 项类别', '6a. **定理，附反例。**', '6a. **部分完成。**')

old_6a_end = 'B-17 的越沿式是 `Chan.Hypotheses.DivReturnsToCenterHyp` 的后件，不带时间上界。'
new_6a_end = old_6a_end + '缺口：`anchor` 外部给定，未配准为读层器读出的最后中枢；落核还需上述核外与步长前提。'
add('第 6a 项末尾，写明未交付部分', old_6a_end, new_6a_end)

old_6c = '及其 `ℚ` 上观测前缀版 `Chan.Proofs.DivergenceCloseout.third_leg_of_observed`'
new_6c = '以及 `Chan.Proofs.DivergenceCloseout.third_leg_of_observed`（`ℚ` 上观测前缀版，除 `b`、`before` 外另需 `bound : z.c.source.last < N` 与 `obs : bounds? (prefixOf x N) z.c.source = some (z.c.range.lo, z.c.range.hi)`，结论相同）'
add('第 6c 项观测前缀版前提', old_6c, new_6c)

start = lines.index('7. **部分完成。** 门禁 14。「不是 `axiom`」：九个都是 `def`（`SymUnimodalBarGroupHyp` 为 `abbrev`），由七步门禁第 7 步 `ENV_AXIOM` 机检。满足与违反见证、去假设反例、正仿射等变三项现行七步门禁没有机检，只能人工核。「依赖闭包不含结论谓词」现行七步门禁没有机检，仓内也没有登记的结论谓词清单；起草与反例先行各用自选代理口径的脚本实算九个假设的闭包，未命中背驰、买卖点与 `ChanDyn` 模块，脚本不在仓内。其余三项逐个：')
end = lines.index('| `Chan.Hypotheses.NonIdenticalTrading` | `ChanTest.HypothesesWitnesses.wit_nonIdenticalTrading_sat` | `ChanTest.Closeout2322Regressions.w28b`、`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.nonIdenticalTrading_mapMarketAffine_iff`（任意 `a`、`b`） |')
old_table = '\n'.join(lines[start:end + 1])
new_table = '''7. **部分完成。** 门禁 14。「不是 `axiom`」：九个都是 `def`（`SymUnimodalBarGroupHyp` 为 `abbrev`），由七步门禁第 7 步 `ENV_AXIOM` 机检。满足与违反见证、去假设反例、正仿射等变三项没有机检，只能人工核。「依赖闭包不含结论谓词」也没有机检或登记的结论谓词清单；起草与反例先行各用自选代理口径的脚本实算九个假设的闭包，未命中背驰、买卖点与 `ChanDyn` 模块，脚本不在仓内。

下表判例均用手给输入、市场、路径或读层器，全称参数以签名准。五项动力学假设的联合满足见证与本票新增单项见证见第 1 项，去假设细节见第 5 项。`Chan.Hypotheses.SymUnimodalBarGroupHyp` 只有正缩放等变，含平移的正仿射要求未交付。

| 命名假设 | 满足与违反见证 | 所在条件定理去假设 | 等变 |
|---|---|---|---|
| `Chan.Hypotheses.LivenessHyp` | 满：`ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0`，另见联合见证；违：`ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound` | 见 5b，缺 T2 版 | `Chan.Proofs.HypothesesBasics.livenessHyp_posAffine_iff`（以两读层器在对应前缀上的段来源与方向对应为前提） |
| `Chan.Hypotheses.InertiaHyp` | 见第 1 项及联合见证 | 三条界见第 3 项 | `Chan.Proofs.HypothesesBasics.inertiaHyp_posAffine_iff` |
| `Chan.Hypotheses.ExhaustionHyp` | 满：`ChanTest.Closeout2322Regressions.w25`，另见联合见证；违：`ChanTest.DynamicsCrossingWitnesses.wit_crossed_without_budget` | 见 5a、5b，缺 `core_hit_in_closed_window` 一条 | `Chan.Proofs.HypothesesBasics.exhaustionHyp_posScale_iff`（推力正缩放）、`Chan.Proofs.HypothesesBasics.exhaustionHyp_residual_posAffine_iff`（回复场共变） |
| `Chan.Hypotheses.PullbackHyp` | 满与违均见 `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`，另有联合满足见证 | 同上 | `Chan.Proofs.HypothesesBasics.pullbackHyp_posAffine_iff` |
| `Chan.Hypotheses.LinearPullbackHyp` | 满与固定参数违反见 `ChanTest.Closeout2322Regressions.Paper.PullbackRegression.w26_incomparable_pullbacks`；全参数违反见第 1 项 | 不是条件定理的前提；换入越沿定理见 5a 末条 | `Chan.Proofs.HypothesesBasics.linearPullbackHyp_posAffine_iff`（`κ` 不变、`slack` 乘 `a`） |
| `Chan.Hypotheses.SymUnimodalBarGroupHyp` | 满：`ChanTest.Closeout2322Regressions.w27`，奇长满足与违反见第 1 项 | 不是条件定理的前提；对称求和去对称见 5b | 仅正缩放：`Chan.Proofs.HypothesesBasics.symUnimodalBarGroupHyp_posScale_iff`；另 `Chan.Proofs.HypothesesBasics.halfPeakArea_scale` |
| `Chan.Hypotheses.DivReturnsToCenterHyp` | 满：`ChanTest.DynamicsCrossingWitnesses.wit_active_agreement`；违：`ChanTest.DynamicsCrossingWitnesses.wit_consol_refutes_divReturnsToCenterHyp`、`ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp` | 是结论不是前提；去背驰前提见 5b | `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff`（以判据与最近枢配准真值对应为前提） |
| `Chan.Hypotheses.EfficientPriceMarket` | 满：`ChanTest.Closeout2322Regressions.Paper.w28a`；违反见第 1 项 | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.efficientPriceMarket_posAffine_iff`（以估值对应为前提）、`Chan.Proofs.HypothesesBasics.tradePrice_mapMarketAffine` |
| `Chan.Hypotheses.NonIdenticalTrading` | 满足见第 1 项；违：`ChanTest.Closeout2322Regressions.w28b`、`Chan.Proofs.HypothesesBasics.exists_efficient_identical_market_for_path` | 不是条件定理的前提 | `Chan.Proofs.HypothesesBasics.nonIdenticalTrading_mapMarketAffine_iff`（任意 `a`、`b`） |'''
add('第 7 项整段，补手给限定并压缩表格', old_table, new_table)

old_core = line_with('- `Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` 的四个前提')
new_core = '- 第 6a 项的 `anchor` 未与读层器最后中枢配准；`Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` 四前提无联合内核见证（仅脚本实例），两条 `core_hit_in_*` 去「离开时刻严格在核外」的反例也未入库。未排期。'
add('「留给后续」第 6a 项缺口', old_core, new_core)

old_inertia = line_with('- 去惯性反例 `caseFPath`')
new_inertia = '- 入库去惯性反例只覆盖 `t = 3` 的空区间；同一 `caseFPath` 在 `t = 4`、`s = 3` 的 `(3, 4]` 上第三条界也失效，`i = 7` 另有一处二阶差分超界，均未扩写入库。只在见顶处违反惯性且第三条界在非空区间失效的更强反例、三条惯性界各自前提的可满足实例，均未入库。未排期。'
add('「留给后续」去惯性反例覆盖', old_inertia, new_inertia)

old_affine = line_with('- `Chan.Proofs.HypothesesBasics.divReturnsToCenterHyp_posAffine_iff`')
new_affine = old_affine + '`Chan.Hypotheses.SymUnimodalBarGroupHyp` 只有正缩放等变，含平移的正仿射口径与陈述另裁。'
add('「留给后续」正仿射缺口', old_affine, new_affine)

old_t2 = line_with('- 第 5b 项所列')
new_t2 = '- 第 5b 项的 T2 直接去假设反例及其余辅助形式前提的逐项反例均未写，未排期。'
add('「留给后续」第 5b 项承接', old_t2, new_t2)

applied = draft
for position, old, new in replacements:
    assert applied.count(old) == 1, ('while applying', position, applied.count(old))
    applied = applied.replace(old, new, 1)

(root / 'replacements.json').write_text(json.dumps({'draft-2730.md': replacements}, ensure_ascii=False, indent=2) + '\n')
(root / 'applied-draft-2730.md').write_text(applied)
print('replacements', len(replacements))
print('original_bytes', len(draft.encode()), 'applied_bytes', len(applied.encode()))
print('original_chars', len(draft), 'applied_chars', len(applied))
