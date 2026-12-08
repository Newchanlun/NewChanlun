# W4 批 1 关票材料非作者核对报告

## 1. 核对对象与基准

### 1.1 核对对象与 SHA-256 复核

来源分支 `wip/fm-pre-research-mirror`，提交 `995839052a0711d3fb8fad3e12aaec2898848517`，目录 `pre-research/fm-pre-w4-closeout-proof/`。通过 `gh api` 拉取原始字节并独立计算 SHA-256，四份草稿均逐字节一致：

| 文件 | 对应票号 | 核对结果（SHA-256） |
|---|---|---|
| `closeout-2622.md` | `#2622`（FM-20） | `5f5151e98541eecb8e904f0a1d6d623a676f8b508d6f88d7834ab987e6cf6a15`（一致） |
| `closeout-2623.md` | `#2623`（FM-30） | `eacc5e9f61ec31b788c47d9e52ab45227d6ca4b0f744a38dee349a6efaff8dad`（一致） |
| `closeout-2624.md` | `#2624`（FM-40a） | `46b736c0ced36e15fae8da2ee08a7db27449a2494a866dc9230f490ab17ae3d4`（一致） |
| `closeout-2625.md` | `#2625`（FM-40b） | `4b3152582c7431f790680e18f60021211cad23ed36ed211b010da111f6a4af1a`（一致） |

### 1.2 核对基准与独立复现结果

* 源码基线：主干提交 `285b25acc9be0e057989f286ebf264c93dfa3ba5`（PR `#2643` squash 提交；PR `#2635` squash 提交 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`）。
* GitHub 记录基线：四张证明票（`#2622`、`#2623`、`#2624`、`#2625`）、两张关联目标票（`#2598`、`#2630`）及两张 PR（`#2635`、`#2643`）的正文与全部评论。
* Lean 4 批量 `#check`（第 1 类）：在 OrbStack Linux 容器（Lean 4.36.0，只读绑定挂载 `golden-packages-v4.36.0`，未编 Mathlib）中，提取四份草稿出现的全部全限定名共 207 个（`closeout-2622.md` 73 个、`closeout-2623.md` 46 个、`closeout-2624.md` 37 个、`closeout-2625.md` 51 个；正文与自查表集合 100% 一致，无漏反引号的 `Chan.*` 或 `ChanTest.*` 名字），生成 `CheckAll.lean` 批量 `#check`，207/207 全部通过（退出码 0，完整类型输出见 `logs/check_all.log`）。另对订正句新增引用的 3 个原主干声明 `ChanTest.Closeout2322Regressions.w7`、`ChanTest.Closeout2322Regressions.w8`、`ChanTest.Closeout2322Regressions.w9` 执行了独立 `#check`，3/3 全部通过。
* 源码行号、定理数与声明锁复核（第 5、6 类）：
  * 207 条自查表 `文件:行号` 与主干 `285b25acc9be0e057989f286ebf264c93dfa3ba5` 源码声明首行 207/207 精确一致（见 `logs/source_counts.log`）。
  * 15 个新增公开文件的行首 `^theorem[[:space:]]` 计数与四份草稿「数字一览」及「判例与反例」总数全部一致：`CenterBasics` 73、`CenterBasicsWitnesses` 11、`CenterBasicsDual` 2；`KlineBasics` 27、`KlineBasicsWitnesses` 6、`KlineBasicsDelay` 4、`KlineBasicsDelayWitnesses` 4、`KlineBasicsSettled` 4、`KlineBasicsSettledWitnesses` 4；`ProxyKernel` 62、`ProxyKernelWitnesses` 3、`ProxyKernelMacd` 5、`ProxyKernelMacdWitnesses` 2；`StructImpulseBasics` 60、`StructImpulseWitnesses` 23。
  * `formal_math/Chan/Proxy/` 三个文件显式顶层声明计 `Ema.lean` 17、`Macd.lean` 12、`MaArea.lean` 6，合计 35 项；`formal_math/statement-lock.json` 共 3664 键，其中 `Chan.Proxy.*` 0 键。
* 独审原评摘录、绑定信息、URL 与文风复核（第 5、6 类）：
  * PR `#2635` 五轮原评与 PR `#2643` 两轮原评的结论首段均与 GitHub 原评论逐字节一致（见 `logs/quotes_style.log`）。
  * 两张 PR 的 squash 提交、最终独审绑定（`head_sha`、`base_sha`、`base_branch`、`patch-id`）与 PR `#2635` 机械重绑定表均与原评逐字节一致，且在相关草稿之间一致（见 `logs/records_numbers.log`）。
  * 草稿全部 GitHub 链接与评论编号均存在且指向正确对象。
  * 课号引用仅复述票面已有编号（`#2622`：`054:24`、`020:60`；`#2624`：`063:24`；`#2623`、`#2625` 无课号），未新增原典判断。
  * 全文零出现「完整」「全部解决」「充分」「彻底」「完美」「完全」及破折号。

---

## 2. 四份草稿总判定

| 草稿 | 对应票号 | 判定 | 需订正处数 |
|---|---|---|---:|
| `closeout-2622.md` | `#2622`（FM-20） | 订正后可发布 | 2 |
| `closeout-2623.md` | `#2623`（FM-30） | 可发布 | 0 |
| `closeout-2624.md` | `#2624`（FM-40a） | 订正后可发布 | 4（发布区 2 + 非发布区 2） |
| `closeout-2625.md` | `#2625`（FM-40b） | 订正后可发布 | 4（发布区 3 + 非发布区 1） |

说明：四份草稿的「待主控定」与「自查表」属于非发布区，供主控发布前决策与核对使用；为避免主控依据错误提示作决策，非发布区发现的事实错误或联动项一并列入订正清单。

---

## 3. 可直接替换的订正清单

### 3.1 `closeout-2622.md`（2 处）

#### 订正 2622-1：待证清单第 8 项（第 21 行，第 2 类转述精度）

* **原文**：
  > 8. **内核见证：回试触边。** `ChanTest.CenterBasicsWitnesses.w054src_touch_is_oscillation` 在文件标为 054:24 原文次序的样本里给出：回试恰触核下沿，仍延伸，不成立正式三卖。仿该处的数值样本见 `ChanTest.CenterBasicsWitnesses.w054_touch_is_oscillation` 与 `ChanTest.CenterBasicsWitnesses.w054_touch_extends`。未承担票面所列 020:60 字面版本，票面明确划给审计线。
* **替换**：
  > 8. **内核见证：回试触边。** `ChanTest.CenterBasicsWitnesses.w054src_touch_is_oscillation` 在文件标为 054:24 原文次序的样本里给出：核为 [12, 18]，回试恰触核下沿时仍延伸，离开下标 2 上的正式三卖为假（该下标本身亦不满足起点加 3 的下界，详见下述反事实判例）。在满足起点加 3 下界的仿数值样本上，回试触边归震荡与延伸见 `ChanTest.CenterBasicsWitnesses.w054_touch_is_oscillation` 与 `ChanTest.CenterBasicsWitnesses.w054_touch_extends`。未承担票面所列 020:60 字面版本，票面明确划给审计线。
* **依据**：`formal_math/ChanTest/CenterBasicsWitnesses.lean` 第 109 至 121 行，以及 PR `#2635` 正文第 91 行与第一轮原评（`issuecomment-7505009624`）。在 `window? xs054src 0 3` 中 `z.start = 0`，离开下标 `2 < z.start + 3`，即便把回试段顶价从 12 改为 11，`thirdSellAt` 在下标 2 仍为 `false`（由 `w054src_counterfactual_formal_third_sell_false` 见证）。原句直接并列「回试恰触核下沿，仍延伸，不成立正式三卖」，读者容易把下标 2 上正式三卖为假误读为仅由触边所致。

#### 订正 2622-2：未决与转出（第 39 行，第 7 类目标票闭环）

* **原文**：
  > * B-37：次级震荡中点越界一层转 #2630，见 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501784547。
* **替换**：
  > * B-37：次级震荡中点越界一层转 #2630，转出见 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501784547 ，目标票接收登记见 https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7501788193 （#2630 后续审查中 `Fm84B37.lean` 仅覆盖字面窗口与无升级边界模型，实际终结层仍留空，见 https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7504006801 ）。
* **依据**：`#2630` 评论 2（`7501788193`）确有 B-37 接收登记；评论 3（`7504006801`）及 `#2598` 评论 3（`7508908486`）确认实际终结层仍留空。原句仅给出转出方评论链接，缺少目标票登记闭环。

---

### 3.2 `closeout-2623.md`（0 处）

全稿无订正项，可直接发布。全部 46 个全限定名 `#check` 通过；延迟与稳定 8 条定理的 `[LinearOrder P]`、`[Nontrivial P]`、`[Nonempty P]` 前提及 14 条见证的具体数值与主干源码逐条相符。

---

### 3.3 `closeout-2624.md`（4 处）

#### 订正 2624-1：待证清单第 6 项（第 15 行，第 3 类结论类别）

* **原文**：
  > 6. **内核反例：读数分离。** `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite` 对两条给定柱列见证红柱正和和带号和比较反向；`ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite` 把分离落实在通过 MACD 计算的两条价格路径上。`Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples`、`Chan.Proofs.ProxyKernel.fine_ema_separates` 针对两条指定细价路径：奇数时刻采样相同，但使用同一 α<1 的 EMA 时，细读数在时刻 3 不同。`ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates` 给出这两条路径的小参数 MACD 倍柱对照。未承担任意调参、任意指标或整张粗周期图的结论，063:24 一类说法的登记仍归票面所述审计线 B 组。
* **替换**：
  > 6. **反例（定理与内核见证）：读数分离。** `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite` 对两条给定柱列见证红柱正和和带号和比较反向；`ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite` 把分离落实在通过 MACD 计算的两条价格路径上。`Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples`、`Chan.Proofs.ProxyKernel.fine_ema_separates` 为针对两条指定细价路径的定理：奇数时刻采样相同，但对任意 α<1 的同一 EMA 参数，细读数在时刻 3 不同。`ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates` 给出这两条路径的小参数 MACD 倍柱对照。未承担任意调参、任意指标或整张粗周期图的结论，063:24 一类说法的登记仍归票面所述审计线 B 组。
* **依据**：`formal_math/Chan/Proofs/ProxyKernel.lean` 第 1082 至 1096 行中，`fine_ema_separates (p : EmaParams) (h : p.alpha < 1)` 对任意满足 `p.alpha < 1` 的参数全称量化，是 `Chan/Proofs/` 里的参数化反例定理，而非 `ChanTest/` 的闭 `decide +kernel` 见证。原标签「内核反例」把定理与闭内核见证混为一类。

#### 订正 2624-2：未决与转出（第 35 行，第 7 类目标票登记链接）

* **原文**：
  > * formal_math/Chan/Proxy/ 三个文件按显式顶层声明计有 35 项，均不在声明锁；本票冻结评论和 PR #2635 正文将此事指向 #2598。本票和两张证明 PR 未改这三个文件，见 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501873518 与 PR #2635 正文。
* **替换**：
  > * formal_math/Chan/Proxy/ 三个文件按显式顶层声明计有 35 项，均不在声明锁；此事已登记在 #2598 补记评论，见 https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518 。本票和两张证明 PR 未改这三个文件，见 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501873518 与 PR #2635 正文。
* **依据**：`#2598` 评论 2（`https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518`）已明确补记 `formal_math/Chan/Proxy/` 的 35 个顶层声明不在声明锁里并留给 `#2598` 定。

#### 订正 2624-3：待主控定（第 124 行，非发布区，第 7 类直接事实错误）

* **原文**：
  > * 第 6 项的跨周期部分建议保留「固定两条价格路径、固定采样方式」的反例范围；票面只指审计线 B 组，发布时不代填审计票号。声明锁事项由本票冻结评论和 PR #2635 正文指向 #2598；直接读 #2598 的票面与评论未见这条单列。请确认是否只按既有指向表述，或由主控在相应清单另补索引。
* **替换**：
  > * 第 6 项的跨周期部分建议保留「固定两条价格路径、固定采样方式」的反例范围；票面只指审计线 B 组，发布时不代填审计票号。声明锁事项已核实登记在 #2598 补记评论（https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518），发布时可直接引用该链接，无需另补索引。
* **依据**：原句声称「直接读 #2598 的票面与评论未见这条单列」，与 `#2598` 实际评论 2 直接相悖。

#### 订正 2624-4：自查表数字出处（第 176 行，非发布区同步订正）

* **原文**：
  > * 第 6 项与判例节的路径、窗口、下标、比较数值来自自查表中的判例及同文件的样本定义。审计位置沿用票面第 6 项。三个代理文件及 35 个声明的口径见本票冻结评论、PR #2635 正文与本工位的 proxy-count.log；#2598 是两者所指的去向。
* **替换**：
  > * 第 6 项与判例节的路径、窗口、下标、比较数值来自自查表中的判例及同文件的样本定义。审计位置沿用票面第 6 项。三个代理文件及 35 个声明的口径见本票冻结评论、PR #2635 正文、#2598 补记评论（https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518）与本工位的 proxy-count.log。
* **依据**：与订正 2624-2、2624-3 保持一致。

---

### 3.4 `closeout-2625.md`（4 处）

#### 订正 2625-1：待证清单第 3 项第二段（第 11 行，第 2 类签名转述与术语偏差）

* **原文**：
  >    在 some s 口径下，`Chan.Proofs.StructImpulseBasics.inside_profile` 给出局部且单段取零但不可加，`Chan.Proofs.StructImpulseBasics.sumSingles_profile` 给出局部且可加但不满足单段取零，`Chan.Proofs.StructImpulseBasics.compensated_profile` 对任意 s 给出可加且该口径单段取零但非局部。此外 `Chan.Proofs.StructImpulseBasics.incoming_profile` 给出按来速读时可加、以该段自己的投影首速检查时取零，但非局部且不满足检查所有来速的口径；`Chan.Proofs.StructImpulseBasics.fixed_rest_profile` 给出每窗从零重置时局部、不可加且任一口径的单段取零均不成立。
* **替换**：
  >    两两满足的见证为：`Chan.Proofs.StructImpulseBasics.inside_profile` 给出局部且满足 none 口径单段取零（由 `Chan.Proofs.StructImpulseBasics.single_scopes_agree_on_local` 亦满足任一 some s 口径）但不可加，`Chan.Proofs.StructImpulseBasics.sumSingles_profile` 对任一 SingleZero 参数给出局部且可加但不满足单段取零，`Chan.Proofs.StructImpulseBasics.compensated_profile` 对任意 s 给出可加且在 some s 口径下单段取零但非局部。此外 `Chan.Proofs.StructImpulseBasics.incoming_profile` 给出按来速读时可加、以该单段自身的投影速度检查时取零，但非局部且不满足检查所有来速的口径；`Chan.Proofs.StructImpulseBasics.fixed_rest_profile` 给出每窗从零重置时局部、不可加且任一口径的单段取零均不成立。
* **依据**：`formal_math/Chan/Proofs/StructImpulseBasics.lean` 第 590、611、628、660、690 行与 Lean `#check` 输出：`inside_profile` 的签名是 `WindowLocal F ∧ SingleZero none F ∧ ¬ CutAdditive d F`（不是直接陈述 `some s`）；`sumSingles_profile` 对任意 `test : Option (ImpulseLeg → ℚ)` 量化；仅 `compensated_profile` 直接在 `SingleZero (some s)` 口径下陈述。另，`incoming_profile` 中的 `fun l => l.speedAlong d` 是单段 `l` 沿方向 `d` 的投影速度，单段不存在「首速」。

#### 订正 2625-2：待证清单第 4 项（第 13 行，第 2 类前提显式化与第 3 类结论界定）

* **原文**：
  > 4. **部分完成：固定组合型的端价线性。** `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff_linear`、`Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff_linear`、`Chan.Proofs.StructImpulseBasics.impulseZero_endpointDiff_linear` 都要求 `Chan.Proofs.StructImpulseBasics.WindowPriceMix`：段数相同，逐段固定方向与来源跨度、端价按系数组合；带前驱时前驱另满足 `Chan.Proofs.StructImpulseBasics.LegPriceMix` 且各自相接，指定起速时起速也须同系数组合。`Chan.Proofs.StructImpulseBasics.impulseZero_posVar_linear_on_common_branch` 则要求系数非负、起速同系数组合，且两基窗对应速度增量逐项同为非负或同为非正，含来速到首速的增量。未承担只固定组合型即有无条件正变差线性；入库有跨增量符号界的反例。
* **替换**：
  > 4. **定理，附反例：固定组合型的端价线性。** `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff_linear`、`Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff_linear`、`Chan.Proofs.StructImpulseBasics.impulseZero_endpointDiff_linear` 都要求 `Chan.Proofs.StructImpulseBasics.WindowPriceMix`：段数相同，逐段固定方向与来源跨度、端价按系数组合；带前驱时前驱另满足 `Chan.Proofs.StructImpulseBasics.LegPriceMix` 且各自相接，指定起速时起速也须同系数组合。`Chan.Proofs.StructImpulseBasics.impulseZero_posVar_linear_on_common_branch` 在满足 `WindowPriceMix` 之外，另要求系数非负、起速同系数组合，且两基窗对应速度增量逐项同为非负或同为非正，含来速到首速的增量。只固定组合型并不蕴含无条件正变差线性，已由入库内核反例 `ChanTest.StructImpulseWitnesses.fixed_shape_positive_variation_not_additive` 否定；正变差同号分片线性在主干仅对 `impulseZero` 直接成文，未单列 `impulseIn`、`impulsePre` 的包装定理。
* **依据**：(a) `formal_math/Chan/Proofs/StructImpulseBasics.lean` 第 933 至 940 行签名中，`impulseZero_posVar_linear_on_common_branch` 显式依赖 `WindowPriceMix a b w₁ w₂ w`，原句「则要求」容易被读成替代 `WindowPriceMix`；(b) 无条件正变差线性是假命题且已由内核反例否证，不应笼统写成未证空白；(c) 真正未在主干单列的是 `impulseIn`、`impulsePre` 版本的正变差同号分片包装定理（若主控因缺后两者的包装定理而保留「部分完成」标签，也应保留上述后半句以准确区分已否证的假命题与未单列的包装定理）。

#### 订正 2625-3：待证清单第 6 项（第 17 行，第 4 类票面半句遗漏补对照）

* **原文**：
  > 6. **部分完成：四组分离判例及跨组合型。** A、B、C、G 分别见 `ChanTest.StructImpulseWitnesses.caseA_predecessor_reverses_comparison`、`ChanTest.StructImpulseWitnesses.caseB_slow_acceleration_reverses_comparison`、`ChanTest.StructImpulseWitnesses.caseC_single_leg_masks_speed`、`ChanTest.StructImpulseWitnesses.caseG_last_leg_slows_but_red_area_rises`；B、C 的同一价格列前驱、红柱对照另见 `ChanTest.StructImpulseWitnesses.caseB_original_comparators`、`ChanTest.StructImpulseWitnesses.caseC_original_comparators`。`ChanTest.StructImpulseWitnesses.readings_jump_across_merge`、`ChanTest.StructImpulseWitnesses.dip_formula_closed`、`ChanTest.StructImpulseWitnesses.uniform_gap_closed` 给的是有限个具体回吐量与合并窗的读数或差距。未承担一般跨组合型不连续或回吐趋零的极限，带参数的两个全称式未入库，见 PR #2635 正文及其 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)。
* **替换**：
  > 6. **部分完成：四组分离判例及跨组合型。** A、B、C、G 分别见 `ChanTest.StructImpulseWitnesses.caseA_predecessor_reverses_comparison`、`ChanTest.StructImpulseWitnesses.caseB_slow_acceleration_reverses_comparison`、`ChanTest.StructImpulseWitnesses.caseC_single_leg_masks_speed`、`ChanTest.StructImpulseWitnesses.caseG_last_leg_slows_but_red_area_rises`；B、C 的同一价格列前驱、红柱对照另见 `ChanTest.StructImpulseWitnesses.caseB_original_comparators`、`ChanTest.StructImpulseWitnesses.caseC_original_comparators`。票面提及的原主干 `ChanTest.Closeout2322Regressions.w7`、`ChanTest.Closeout2322Regressions.w8`、`ChanTest.Closeout2322Regressions.w9` 核验的是向下单腿、带基速单腿与首破对照，不替代本票四组与跨组合型样本。`ChanTest.StructImpulseWitnesses.readings_jump_across_merge`、`ChanTest.StructImpulseWitnesses.dip_formula_closed`、`ChanTest.StructImpulseWitnesses.uniform_gap_closed` 给的是有限个具体回吐量与合并窗的读数或差距。未承担一般跨组合型不连续或回吐趋零的极限，带参数的两个全称式未入库，见 PR #2635 正文及其 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)。
* **依据**：`#2625` 票面第 6 项原话含「主干 `ChanTest/Closeout2322Regressions.lean` 的 `w7`、`w8`、`w9` 已有一部分，立项时对照」，原草稿未作交代。经读源码（`formal_math/ChanTest/Closeout2322Regressions.lean` 第 83、86、103 行）并经 Lean `#check` 确认，三项核验的分别是向下单腿、带基速单腿与首破对照，不替代本票样本。若主控采用此替换，非发布区自查表可同步补列该三项（`formal_math/ChanTest/Closeout2322Regressions.lean`:83、86、103）。

#### 订正 2625-4：待主控定（第 88 行，非发布区同步订正）

* **原文**：
  > * 第 4 项建议记「部分完成」：端点差按固定结构线性，正变差另限对应增量同号的分片，且系数非负。
* **替换**：
  > * 第 4 项建议由主控在「定理，附反例」与「部分完成」间二选一：无条件正变差线性已由内核反例 `ChanTest.StructImpulseWitnesses.fixed_shape_positive_variation_not_additive` 否证，非未证空白；主干仅缺 `impulseIn`、`impulsePre` 版本的正变差同号分片包装定理。
* **依据**：与订正 2625-2 保持一致。

---

## 4. 逐段核过无错的节与句数

句数按中文句号、问号、感叹号及无句末标点的独立条文统计（表格与代码块不计入句数，详见 `logs/sentence_counts.log`）：

### `closeout-2622.md`（共 107 句，2 处订正，其余 105 句核过无错）
* 待证清单：32 句（第 8 项 1 处订正，其余第 1 至 7 项共 29 句核过无错）
* 补充陈述：4 句（无错）
* 判例与反例：10 句（无错）
* 未决与转出：3 句（第 1 条 1 处订正，其余 2 句核过无错）
* 入库与核验记录：35 句（无错）
* 证明阶梯读数：8 句（无错）
* 数字一览：2 句（无错）
* 待主控定：4 句（无错）
* 自查表：9 句（73 行声明位置全对，数字出处无错）

### `closeout-2623.md`（共 122 句，0 处订正，全部核过无错）
* 待证清单：25 句（无错）
* 补充陈述：最小确认延迟：21 句（无错）
* 判例与反例：12 句（无错）
* 未决与转出：3 句（无错）
* 入库与核验记录：35 句（无错）
* 证明阶梯读数：11 句（无错）
* 数字一览：2 句（无错）
* 待主控定：4 句（无错）
* 自查表：9 句（46 行声明位置全对，数字出处无错）

### `closeout-2624.md`（共 115 句，4 处订正，其余 111 句核过无错）
* 待证清单：25 句（第 6 项 1 处订正，其余第 1 至 5 项核过无错）
* 补充陈述：17 句（无错）
* 判例与反例：6 句（无错）
* 未决与转出：4 句（第 1 条 1 处订正，其余核过无错）
* 入库与核验记录：35 句（无错）
* 证明阶梯读数：9 句（无错）
* 数字一览：2 句（无错）
* 待主控定：4 句（第 2 条 1 处订正，其余核过无错）
* 自查表：13 句（37 行声明位置全对；数字出处第 5 条 1 处同步订正，其余无错）

### `closeout-2625.md`（共 100 句，4 处订正，其余 96 句核过无错）
* 待证清单：28 句（第 3 项第二段、第 4 项、第 6 项共 3 处订正，其余核过无错）
* 判例与反例：20 句（无错）
* 未决与转出：3 句（无错）
* 入库与核验记录：26 句（无错）
* 证明阶梯读数：6 句（无错）
* 数字一览：2 句（无错）
* 待主控定：4 句（第 1 条 1 处同步订正，其余核过无错）
* 自查表：11 句（51 行声明位置全对，数字出处无错）

---

## 5. 三处「部分完成」逐项判定（第 3 类重点核对）

1. **`#2622` 第 7 项（震荡结束与次级越界）：记「部分完成」准确。**
   * 主干已有：现接口的正式破坏等价于存在正式第三类事件（`destroyed_iff`），且破坏推出存在紧随离开段的回试段同向严格离核（`destroyed_imp_back_leaves`）。
   * 真正缺失：票面要求覆盖的 B-37「同级震荡未升级且实际终结时，次级震荡中点越界」一层。现 M5 `Center` 接口缺少同级监控状态与实际终结次级震荡读取器，一般 `[LinearOrder P]` 缺少中点运算，且 `Chan/Audit/Math/Fm84B37.lean` 仅覆盖字面窗口与无升级边界模型、未覆盖实际终结层（见 `#2630#issuecomment-7504006801`）。该层已正式转 `#2630`。
2. **`#2625` 第 4 项（固定组合型的端价线性）：建议改记「定理，附反例」（若主控保留「部分完成」，须明示缺口仅为 `impulseIn`/`impulsePre` 包装定理）。**
   * 主干已有：三种端点差读数的无条件 `WindowPriceMix` 线性定理（`impulseIn_endpointDiff_linear`、`impulsePre_endpointDiff_linear`、`impulseZero_endpointDiff_linear`），`impulseZero .posVar` 在非负系数与逐项同号增量分片上的线性定理（`impulseZero_posVar_linear_on_common_branch`），以及否证「去掉同号条件后正变差可加」的内核反例（`fixed_shape_positive_variation_not_additive`）。
   * 判定理由：去掉同号条件后的无条件正变差线性已被反例否证，不是未证的真命题。按票面「至少覆盖端点差，并给出正变差只在增量不跨符号的分片线性」的口径，实质结论已由定理与反例覆盖；主干唯一未单列的是 `impulseIn .posVar`、`impulsePre .posVar` 版本的分片线性包装定理（数学上可经 `incoming_at_first` 与 `impulsePre_eq_impulseZero` 归约）。
3. **`#2625` 第 6 项（四组分离判例及跨组合型）：记「部分完成」准确。**
   * 主干已有：A、B、C、G 四组分离判例（含 B、C 同价格列前驱与红柱对照，共 6 条内核见证；原主干 `Closeout2322Regressions.w7`、`w8`、`w9` 经核不替代）以及跨组合型的参数化定义 `dip` 与 3 条有限闭数值判例（覆盖 `1/10`、`1/100`、`1/1000`、`2` 四个回吐量）。
   * 真正缺失：票面所列「跨组合型不连续」的一般参数化结论（对任意 `0 < ε` 量化的一致间隔或 `ε → 0` 极限）。PR `#2635` 修订过程中原先拟入库的两条带参数定理（`readings_dip_formula`、`readings_uniform_gap_across_merge`）在第二轮前移出、未入库，且未指定转出票。

---

## 6. 第 7 类去向闭环核对总表

| 来源票 | 未决/转出事项 | 草稿指向 | 目标票实际登记核查 | 核对结论 |
|---|---|---|---|---|
| `#2622` | B-37 次级震荡中点越界一层 | `#2630` | 已登记：`#2630` 评论 2（`https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7501788193`）；后续审查确认实际终结层仍留空（`#2630#issuecomment-7504006801`、`#2598#issuecomment-7508908486`） | 目标票已落地，草稿需补目标票接收链接（见订正 2622-2） |
| `#2624` | `formal_math/Chan/Proxy/` 35 个显式顶层声明不在声明锁 | `#2598` | 已登记：`#2598` 评论 2（`https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518`）明确补记该 35 项留给 `#2598` 定 | 目标票已落地，草稿第 124 行误称未见单列，必须订正（见订正 2624-2、2624-3、2624-4） |
| `#2622` | 第 8 项 `020:60` 字面含等号版 | 审计线（未写票号） | 票面第 8 项明确划给审计线，未给审计票号 | 属尚无具体票号的既定归口，草稿未虚构票号；提请主控知悉 |
| `#2624` | 第 6 项 `063:24` 跨周期说法登记 | 审计线 B 组（未写票号） | 票面第 6 项明确划给审计线 B 组，未给审计票号 | 属尚无具体票号的既定归口，草稿未虚构票号；提请主控知悉 |
| `#2625` | 默认力度实例选定 | FM-42（未写票号） | 票面明确留给 FM-42，未给 issue 编号 | 属尚无具体票号的既定归口，草稿未虚构票号；提请主控知悉 |
| `#2625` | 第 6 项跨组合型带参数全称式未入库 | 未指定转出票 | PR `#2635` 正文与评论仅记两条带参数定理未入库，无转出票 | 无去向；提请主控决定是作为本票保留缺口关票还是另开后续票 |
| 四票共用 | `formalization.yaml` 与 `HISTORY.md` 若需修改 | 同批 `decl` 收尾 PR（尚无 PR 号） | 四票票面均注明本票不改这两份文件，收尾时由同批 `decl` PR 统一处理 | 属尚无收尾 PR 号的既定归口，草稿表述与票面一致 |
