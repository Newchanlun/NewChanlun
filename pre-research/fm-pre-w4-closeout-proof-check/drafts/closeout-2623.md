## 结论对账（FM-30，#2623）

### 待证清单

1. **定理：输出无包含。** `Chan.Proofs.KlineBasics.klineNormalize_inclusionFree` 对任意线性序价格域、初始方向策略及原始 K 线列成立。`Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict` 给出每对相邻项的两个端点同时严格升或同时严格降；无包含说的是相邻合并项，不是任意两项。

2. **定理：第二遍规范化保持值域列。** `Chan.Proofs.KlineBasics.klineNormalize_idempotent_range` 的两遍初始方向可以分别任取。输入第二遍的是第一遍的值域列，比较的也是两遍输出的值域列。`Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree` 给出相邻无包含的输入按该遍输入下标逐根变成单根记录。未承担跨两遍原样保留来源跨度、根数或极值下标；冻结评论明确记有不重排便比较整条记录的两根反例，见 https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501785862。

3. **定理：原始根数及来源跨度。** `Chan.Proofs.KlineBasics.klineNormalize_rawCount_sum` 给出各合并项原始根数之和等于输入长度。`Chan.Proofs.KlineBasics.klineNormalize_source_chain` 给出前项末下标加 1 等于后项首下标；`Chan.Proofs.KlineBasics.klineNormalize_head_source`、`Chan.Proofs.KlineBasics.klineNormalize_getLast_source` 在相应首项、末项存在时给出首下标为 0、末下标加 1 等于输入长度。`Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff` 处理空列。

4. **定理：换价与镜像。** `Chan.Proofs.KlineBasics.klineNormalize_mapEmb` 对严格保序嵌入成立，固定初始方向，输入逐根换价等于输出逐项按 `Chan.Proofs.KlineBasics.mapMergedBar` 换价，来源跨度与极值下标不变。原主干 `Chan.Proofs.PenInvariantsDual.klineNormalize_dual` 给出镜像时须翻转初始方向，并对原输出逐项取对偶，不另证。

5. **定理：追加后的前缀稳定。** 固定初始策略，`Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix` 说旧输出去掉末项是追加后输出的前缀。给定已有末项，`Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion` 与 `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion` 分别说明追加一根时与末项有包含则只合并末项，没有包含则追加新的单根记录。有包含时按 `Chan.Proofs.KlineBasics.lastDir` 比较最后两项的高点确定方向；不足两项时用初始方向。该定理不宣称每次追加都改写末项。

6. **内核见证：外包线吞掉唯一最高价。** `ChanTest.KlineBasicsWitnesses.swallowA_drops_unique_high` 对单价起步的三根样本在两种初始方向下都见证该现象；`ChanTest.KlineBasicsWitnesses.swallowB_drops_unique_high` 对三个非单价区间在向上初始策略下见证唯一原始最高价未保留。

7. **定理：极值下标如实。** `Chan.Proofs.KlineBasics.klineNormalize_lowAt`、`Chan.Proofs.KlineBasics.klineNormalize_highAt` 对每个输出项给出各下标在该项闭来源跨度内，且对应原始 K 线的低价、高价分别等于该项的低价、高价。这不是该跨度上最低、最高原始价格必然保留的定理。

### 补充陈述：最小确认延迟

追加任务见 https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7502982497。延迟以 `Chan.Defs.Path.DelayedCausal` 的前缀条件计，固定任一初始方向，四种基础读数分别为：

* **定理：归属下标零延迟。** `Chan.Proofs.KlineBasics.fm30DelayOwnerAt` 按原始 K 线下标找首个覆盖它的合并项，返回合并项下标或无值。`Chan.Proofs.KlineBasics.fm30DelayOwnerAt_causal_zero` 证延迟 0 成立；这里读取的是归属下标，不是该项的值域。
* **定理：值域无有限延迟。** `Chan.Proofs.KlineBasics.fm30DelayRangeAt` 按合并输出下标读值域端点或无值；在线性序价格域有 [Nontrivial P] 时，`Chan.Proofs.KlineBasics.fm30DelayRangeAt_unbounded` 对任意自然数 k 否定延迟 k。
* **定理：来源跨度无有限延迟。** `Chan.Proofs.KlineBasics.fm30DelaySpanAt` 按合并输出下标读闭来源跨度或无值；在线性序价格域有 [Nonempty P] 时，`Chan.Proofs.KlineBasics.fm30DelaySpanAt_unbounded` 对任意自然数 k 否定延迟 k。
* **定理：整列根数无有限延迟。** `Chan.Proofs.KlineBasics.fm30DelayOutputCount` 读整列合并项数，与观察下标无关；在线性序价格域有 [Nontrivial P] 时，`Chan.Proofs.KlineBasics.fm30DelayOutputCount_unbounded` 对任意自然数 k 否定延迟 k。

落定读数另分四条陈述：

* **定理：按来源末端读落定值域，延迟 1 成立。** `Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd` 先去掉合并输出的末项，再按原始下标找来源末端恰等于该下标的合并项，返回值域或无值。`Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd_causal_one` 对任意线性序价格域成立。
* **定理：同一落定读数延迟 0 不成立。** `Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd_not_causal_zero` 另需 [Nontrivial P]。所以「最小确认延迟为 1 根」仅适用于这个落定值域读数及该价格域前提，不适用于无条件的整条规范化输出。
* **定理：已落定项的输出下标稳定。** `Chan.Proofs.KlineBasics.fm30Settled_getElem_append` 要求旧输出去末项后下标 j 读到某个合并项；追加任意原始后缀后，新输出去末项再读 j 仍得到该项。
* **定理：已经落定的项在哪个前缀出现。** `Chan.Proofs.KlineBasics.fm30Settled_getElem_end_window` 要求全历史的落定列在下标 j 有该项。以来源末端 i 计，历史里至少还有一根；取 i+1 根的前缀时，落定列在 j 无值；取 i+2 根时读回该项。

### 判例与反例

本票新增公开判例共 14 条（`formal_math/ChanTest/KlineBasicsWitnesses.lean`：6 条；`formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`：4 条；`formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`：4 条）。

* `ChanTest.KlineBasicsWitnesses.swallowA_drops_unique_high`、`ChanTest.KlineBasicsWitnesses.swallowB_drops_unique_high`：输入分别为 [1,1]、[0,0]、[0,2] 与 [8,11]、[5,10]、[3,12]；唯一最高价分别为 2、12，均未保留。`ChanTest.KlineBasicsWitnesses.policy_matters_on_first_inclusion`：在 [5,10]、[6,9] 上，两策略得到 [6,10] 与 [5,9]，不表示所有首对包含都能区分策略。
* `ChanTest.KlineBasicsWitnesses.append_rewrites_last_only`：在该样本后加 [4,7]，原末项变而此前项不变。`ChanTest.KlineBasicsWitnesses.inclusion_not_transitive`：该三个区间出现前两对包含、首末不包含，并给出所列顺序的规范化输出；没有比较不同排列。`ChanTest.KlineBasicsWitnesses.quantizer_does_not_commute`：该量化样本原列规范化有 2 项，量化输入后规范化只有 1 项。
* `ChanTest.KlineBasicsWitnesses.fm30Delay_range_rewrite_witness`、`ChanTest.KlineBasicsWitnesses.fm30Delay_span_rewrite_witness`、`ChanTest.KlineBasicsWitnesses.fm30Delay_count_growth_witness`：在各自构造上，两种初始方向与延迟 0、1、4、16 均展示首项值域改写、首项跨度延长、整列根数增长。`ChanTest.KlineBasicsWitnesses.fm30Delay_owner_zero_witness`：两种策略在该样本内归属零延迟，依次得下标 0、0、1、1。
* `ChanTest.KlineBasicsWitnesses.fm30Settled_end_delay_witness`、`ChanTest.KlineBasicsWitnesses.fm30Settled_index_window_witness`：在低、低、高、高上，两种策略分别按原始末端下标与落定输出下标读，前两根时无值，读到第三根和全列时同值。`ChanTest.KlineBasicsWitnesses.fm30Settled_pending_rewrite_witness`：相应方向下向 [0,1] 追加 [1,1] 或 [0,0]，唯一未落定项改变值域与来源末端。`ChanTest.KlineBasicsWitnesses.fm30Settled_other_index_one_counterexample`：低、低、高样本中，按覆盖归属或输出下标读落定值域，延迟 1 的前缀无值而全列有值。这两种读法不等于按来源末端读。

### 未决与转出

* 票上未登记另行转出的证明事项。若需修改 formalization.yaml 或 HISTORY.md，按票面交同批 decl 收尾。
* 冻结评论记载了带来源字段的记录的更强写法与边界，不纳入本次冻结，见 https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7501785862。

### 入库与核验记录

#### [PR #2635](https://github.com/Newchanlun/NewChanlun/pull/2635)

Squash 提交：`f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。独审各轮原评及结论首段：

* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624
  > **结论：BLOCK。** 阻断第 4、5 项，即源码说明与 PR 正文。265 条定理与冻结类型一致，未发现需要改定理或重写证明的阻断。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463
  > **结论：BLOCK。** 第二轮仅阻断第 5、6 项，共三句 PR 正文。第一轮要求的十一处源码和七处正文均已替换。新头七步闸门全绿，不需要改 Lean 文件。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505982674
  > **结论：PASS+NOTES。第二轮的三句阻断均已按原建议订正，六项核验没有阻断。** 第 4 项的声明结论已独立复现；主控在本机实际执行了哪些命令，和本轮复现的结果分开记录。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506877486
  > **结论：BLOCK。仅第 4 项有一处正文阻断。** 追平未改变本 PR 的八个文件；新头七步全绿，两组模块没有重名或交叉导入。需要改的是第 118 行对本轮核验范围的说明，不需要改 Lean 文件。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931
  > **第五轮结论：PASS。** 第四轮指出的唯一阻断已消除。第 118 行采用了第四轮原评给出的替换文字，正文其余部分逐字节未变。

最终独审绑定，照录末轮原评：

```text
head_sha     12a914d75c67193517c708c9422aee786c8379d6
base_sha     ce46b9dbd552095e368e2dd0253bb966b048b5d2
base_branch  main
patch-id     1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
```

机械重绑定原评：https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
| `verified_head` → `new_head` | `12a914d75c67193517c708c9422aee786c8379d6` → `185d85fe01f41d4213bb3652d56b32d09840b69e` |
| `verified_base` → `new_base` | `ce46b9dbd552095e368e2dd0253bb966b048b5d2` → `7506cfb45214bad9f934ad536ef555303d2ba845` |
| `base_branch` | `main` |
| `patch_id` | `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11` |

#### [PR #2643](https://github.com/Newchanlun/NewChanlun/pull/2643)

Squash 提交：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。独审各轮原评及结论首段：

* https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453
  > 核验者：gpt-6.2-astra，xhigh，非作者独立进程。结论：**BLOCK**。第 4 项有两处定义说明，第 5 项有两处正文表述须改。四项替换均在本评论内。
* https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7509883246
  > **结论：PASS。** 第一轮的四处文字阻断均已消除。返修未改 Lean 声明或证明，合并追平未改 PR 差分，新头上的七步闸门全绿。

最终独审绑定，照录末轮原评：

```text
head_sha=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
base_sha=dbb91e0dbb40e51c31210d7258e54891cb4b56ec
base_branch=main
patch-id=de00ba7c92fce194df63c8a190759d0ba57fa90b
```

机械重绑定原评：https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7510632725。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
| `verified_head` → `new_head` | `782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b` → `94593fe0c19fd18727c28a22fe9026c25f48fff7` |
| `verified_base` → `new_base` | `dbb91e0dbb40e51c31210d7258e54891cb4b56ec` → `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79` |
| `base_branch` | `main` |
| `patch_id` | `de00ba7c92fce194df63c8a190759d0ba57fa90b` |

### 证明阶梯读数

第一批按冻结陈述计条，同一级重试不重复计。第一级 Mac 请求模型 `gemini-4-neon`，`thought_level` 为 `high`，提供方回报实际运行 `gemini-4-neon-high`。尝试 27 条，证出 27 条，其中第一轮 27 条，第二轮才证出 0 条。第二级与第三级各尝试 0 条、通过 0 条；没有不可证报告。来源：[PR #2635 正文](https://github.com/Newchanlun/NewChanlun/pull/2635)「证明的作者与阶梯读数」与[本票的阶梯读数评论](https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7502530981)。

补充陈述，另计：[PR #2643 正文](https://github.com/Newchanlun/NewChanlun/pull/2643)「来源」记本批全部在第一级证出，第二轮才证出的都是 MACD 文件的 5 条。

* 四种基础读数：第一级尝试 4 条、证出 4 条，其中第一轮 4 条、第二轮才证出 0 条。本组 4 条判例随冻结件入库，不计入阶梯。

* 落定读数：第一级尝试 4 条、证出 4 条，其中第一轮 4 条、第二轮才证出 0 条。本组 4 条判例随冻结件入库，不计入阶梯。

由第一级读数，补充陈述第二级、第三级各尝试 0 条、通过 0 条；正文记录没有不可证报告。

### 数字一览

源码基线：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。逐文件按行首 `^theorem[[:space:]]` 计，只有公开定理或判例，不计私有引理、辅助定义及引用的旧定理。

| 入库路径 | 公开 theorem 数 |
|---|---:|
| `formal_math/Chan/Proofs/KlineBasics.lean` | 27 |
| `formal_math/ChanTest/KlineBasicsWitnesses.lean` | 6 |
| `formal_math/Chan/Proofs/KlineBasicsDelay.lean` | 4 |
| `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean` | 4 |
| `formal_math/Chan/Proofs/KlineBasicsSettled.lean` | 4 |
| `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean` | 4 |

### 待主控定

* 第 2 项建议以「第二遍值域列不变」发布，不把来源字段带入幂等。逐根重编号可由相邻无包含定理说明；票上的加强式不单列为入库定理。
* 追加项建议保留四种基础读数与按来源末端读的落定值域的区分；最后一种在非平凡价格域才有最小 1 根的结论。按归属或输出下标读落定值域不能套用这个最小值。

### 自查表

以下是本稿逐个读源码确认的声明。行号从 1 起，指声明首行。

| 全限定名 | 文件与行号 |
|---|---|
| `Chan.Proofs.KlineBasics.klineNormalize_inclusionFree` | `formal_math/Chan/Proofs/KlineBasics.lean`:503 |
| `Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict` | `formal_math/Chan/Proofs/KlineBasics.lean`:510 |
| `Chan.Proofs.KlineBasics.klineNormalize_idempotent_range` | `formal_math/Chan/Proofs/KlineBasics.lean`:552 |
| `Chan.Proofs.KlineBasics.klineNormalize_of_inclusionFree` | `formal_math/Chan/Proofs/KlineBasics.lean`:543 |
| `Chan.Proofs.KlineBasics.klineNormalize_rawCount_sum` | `formal_math/Chan/Proofs/KlineBasics.lean`:605 |
| `Chan.Proofs.KlineBasics.klineNormalize_source_chain` | `formal_math/Chan/Proofs/KlineBasics.lean`:614 |
| `Chan.Proofs.KlineBasics.klineNormalize_head_source` | `formal_math/Chan/Proofs/KlineBasics.lean`:622 |
| `Chan.Proofs.KlineBasics.klineNormalize_getLast_source` | `formal_math/Chan/Proofs/KlineBasics.lean`:635 |
| `Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff` | `formal_math/Chan/Proofs/KlineBasics.lean`:581 |
| `Chan.Proofs.KlineBasics.klineNormalize_mapEmb` | `formal_math/Chan/Proofs/KlineBasics.lean`:829 |
| `Chan.Proofs.KlineBasics.mapMergedBar` | `formal_math/Chan/Proofs/KlineBasics.lean`:18 |
| `Chan.Proofs.PenInvariantsDual.klineNormalize_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean`:1205 |
| `Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix` | `formal_math/Chan/Proofs/KlineBasics.lean`:751 |
| `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion` | `formal_math/Chan/Proofs/KlineBasics.lean`:695 |
| `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion` | `formal_math/Chan/Proofs/KlineBasics.lean`:725 |
| `Chan.Proofs.KlineBasics.lastDir` | `formal_math/Chan/Proofs/KlineBasics.lean`:23 |
| `ChanTest.KlineBasicsWitnesses.swallowA_drops_unique_high` | `formal_math/ChanTest/KlineBasicsWitnesses.lean`:24 |
| `ChanTest.KlineBasicsWitnesses.swallowB_drops_unique_high` | `formal_math/ChanTest/KlineBasicsWitnesses.lean`:33 |
| `Chan.Proofs.KlineBasics.klineNormalize_lowAt` | `formal_math/Chan/Proofs/KlineBasics.lean`:651 |
| `Chan.Proofs.KlineBasics.klineNormalize_highAt` | `formal_math/Chan/Proofs/KlineBasics.lean`:664 |
| `Chan.Defs.Path.DelayedCausal` | `formal_math/Chan/Defs/Path/History.lean`:49 |
| `Chan.Proofs.KlineBasics.fm30DelayOwnerAt` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:15 |
| `Chan.Proofs.KlineBasics.fm30DelayOwnerAt_causal_zero` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:110 |
| `Chan.Proofs.KlineBasics.fm30DelayRangeAt` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:21 |
| `Chan.Proofs.KlineBasics.fm30DelayRangeAt_unbounded` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:181 |
| `Chan.Proofs.KlineBasics.fm30DelaySpanAt` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:26 |
| `Chan.Proofs.KlineBasics.fm30DelaySpanAt_unbounded` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:229 |
| `Chan.Proofs.KlineBasics.fm30DelayOutputCount` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:31 |
| `Chan.Proofs.KlineBasics.fm30DelayOutputCount_unbounded` | `formal_math/Chan/Proofs/KlineBasicsDelay.lean`:250 |
| `Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd` | `formal_math/Chan/Proofs/KlineBasicsSettled.lean`:15 |
| `Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd_causal_one` | `formal_math/Chan/Proofs/KlineBasicsSettled.lean`:112 |
| `Chan.Proofs.KlineBasics.fm30SettledRangeAtEnd_not_causal_zero` | `formal_math/Chan/Proofs/KlineBasicsSettled.lean`:134 |
| `Chan.Proofs.KlineBasics.fm30Settled_getElem_append` | `formal_math/Chan/Proofs/KlineBasicsSettled.lean`:161 |
| `Chan.Proofs.KlineBasics.fm30Settled_getElem_end_window` | `formal_math/Chan/Proofs/KlineBasicsSettled.lean`:173 |
| `ChanTest.KlineBasicsWitnesses.policy_matters_on_first_inclusion` | `formal_math/ChanTest/KlineBasicsWitnesses.lean`:43 |
| `ChanTest.KlineBasicsWitnesses.append_rewrites_last_only` | `formal_math/ChanTest/KlineBasicsWitnesses.lean`:52 |
| `ChanTest.KlineBasicsWitnesses.inclusion_not_transitive` | `formal_math/ChanTest/KlineBasicsWitnesses.lean`:64 |
| `ChanTest.KlineBasicsWitnesses.quantizer_does_not_commute` | `formal_math/ChanTest/KlineBasicsWitnesses.lean`:78 |
| `ChanTest.KlineBasicsWitnesses.fm30Delay_range_rewrite_witness` | `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`:26 |
| `ChanTest.KlineBasicsWitnesses.fm30Delay_span_rewrite_witness` | `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`:36 |
| `ChanTest.KlineBasicsWitnesses.fm30Delay_count_growth_witness` | `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`:46 |
| `ChanTest.KlineBasicsWitnesses.fm30Delay_owner_zero_witness` | `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`:56 |
| `ChanTest.KlineBasicsWitnesses.fm30Settled_end_delay_witness` | `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`:17 |
| `ChanTest.KlineBasicsWitnesses.fm30Settled_index_window_witness` | `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`:29 |
| `ChanTest.KlineBasicsWitnesses.fm30Settled_pending_rewrite_witness` | `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`:40 |
| `ChanTest.KlineBasicsWitnesses.fm30Settled_other_index_one_counterexample` | `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`:58 |

数字出处：

* 票号、题目编号及待证清单顺序见[本票票面](https://github.com/Newchanlun/NewChanlun/issues/2623)；两张 PR 的 squash 提交取 PR 记录；独审轮次、结论、绑定及重绑定取上列原评。
* 各公开定理与判例文件的数字，以及本稿判例总数，取本工位 `orb python3 "$PWD/inventory.py" counts` 输出 `counts.log`；总数为对应判例文件的计数和。自查表行号由同脚本 `index` 模式读取指定检出的源码生成。
* 各轮证出数与升档读数出处见「证明阶梯读数」所链评论与 PR 正文。未升档的尝试及通过数均按 0 记。
* 第 3 项的下标端点、追加项的 k 及 0、1、i+1、i+2 见自查表相应声明；追加任务见 https://github.com/Newchanlun/NewChanlun/issues/2623#issuecomment-7502982497；价格域、各读法限定见 PR #2643「读结论时要带上的限定」与 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453)。判例中的区间、长度、下标、延迟与其他数值见各判例及同文件样本定义。
