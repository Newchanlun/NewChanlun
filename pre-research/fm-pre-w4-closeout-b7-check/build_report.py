import json
from pathlib import Path

root = Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-b7-check')
replacements = json.loads((root / 'replacements.json').read_text())['draft-2730.md']

sections = []
sections.append('''# #2730 结论对账草稿非作者核对

## 结论

改后可发布。需要 13 条替换，全部已写入 replacements.json，并生成 applied-draft-2730.md。应用稿逐条重放通过，每条原句在原草稿中恰好出现一次。

草稿与底稿的 SHA-256 分别为 b176a195dca1f355692b8a220f54af99774fdb1947775683550f8a7271ae909b、e7176d26bc85646e6d5f6549ca16533f931ebb333a2969c824463311253f4450，均与任务书一致。PR #2745 已合入，merge commit 为 1003df70fb14f6b63fd1eb06b862ffc1f16fc607。该提交相对父提交只新增任务书所列两个 Lean 文件。

## A 至 F 核对摘要

A. 完整性：票面第 1、2、3、4、5、6、7、8 项及拆分后的 5a、5b、6a、6b、6c 均有对应条目，无缺项、多项或编号错位。九个命名假设均在第 7 项表中出现。

B. 名字：独立按 namespace、section、end 与声明行重建索引，草稿涉及的 86 个 Chan、ChanTest、ChanDyn 全限定名均在该提交上恰好定位一次，无拼写或命名空间错误。MacdParams.firstValue 也已在 Chan/Proxy/Macd.lean 核到。

C. 描述：已逐条读 69 条被引用 theorem 的 Lean 陈述及相关 def、abbrev、structure，不采用文档串代替签名。两条 core_hit_in_* 的 hout、hcross、hstep 与闭式版 he、hp 均已核；三条惯性界的 stdMacd、a、见顶、DEA 峰值、s < u ≤ t、133、161 均与签名一致；efficientPriceMarket_exists_value 的量词顺序确为先给市场再取估值。原稿第 6c 项漏写观测前缀版的 bound 与 obs，已列替换。第 6b 项压缩稿已保留离开侧方向。表内手给判例已补手给限定。

D. 类别：第 6a 项从严降为部分完成，其余类别可保留。十二处详细判定见下节。

E. 阶梯：票上评论记 27 条冻结陈述全部在第一轮证出，故第一级尝试 27、证出 27；第二、三级没有可跑陈述，故各尝试 0。22 条见证不计入证明阶梯。链接 7570891529 指向该条 #2730 评论。没有把票外读数写成票上读数。

F. 写法与入库：未新增课号行号引文或缠论原文句子；无破折号、装饰性表情符号或评价性过程叙述。两个新增文件、27 与 22 条公开定理、三个 PR 评论链接及 squash 提交号均属实。留给后续已补第 6a 项配准、t = 4 非空区间、惯性界前提实例、辅助形式前提与 SymUnimodalBarGroupHyp 正仿射缺口。原稿 19562 字节，应用稿 19241 字节，净减 321 字节、633 个字符；第 7 项整段由 4069 字节缩为 3770 字节。

## D 项十二处判定

1. 第 1 项类别：保留「反例（内核见证）」。九个假设都有满足与违反见证。EfficientPriceMarket 相对估值定义，恒零估值上的违反是合法违反见证；NonIdenticalTrading 另有 w28b 与 exists_efficient_identical_market_for_path。无需降级。

2. 第 2 项类别：保留「定理」。固定 lastTradeValue 的限定写得明确，exists_efficient_nonIdentical_market_for_path 正是票面所举「任一轨迹由同时满足两前提的市场产生」的形状，另一条覆盖非趋同不成立的情形。efficientPriceMarket_exists_value 不表示任意固定估值均可。

3. 第 6a 项类别：改为「部分完成」。各 Lean 定理本身已证，但 anchor 都是外部给定，没有证明它是当前前缀由读层器读出的最后中枢。衰竭加回复只保证越沿，落核还需核外与步长前提。按票面「回到最后中枢」从严验收，不能标成完整定理交付。

4. 第 6c 项类别：保留「主干已有」。票面原话是弱安全性已由 #2669 入库，本票核对后引用，不是要求再证一个具体读层器的 WeakSafetySpec。四条主干定理与 #2669 第 3a、3b 项相符，具体 WeakSafetySpec 未证的限定必须保留。观测前缀版另有 bound、obs 前提，已补。

5. 第 8 项类别：保留「主干已有」。#2478 决定前件去留，#2484 删除旧命题并加入 DivReturnsToCenterHyp 与充分条件定理，#2296 冻结该假设。票面要求核对批 7 进入条件是否满足，这一处理已完整满足，不要求把它包装成新定理。

6. 第 5b 项推断：成立。5a 第一条保留 PullbackHyp 且任意预算不衰竭，第三条保留预算 1 的 ExhaustionHyp 且任意强度不回复；两者方向均为 .up，都没有 onset 后越沿。分别代入 crossing_in_closed_window，正好是保留另一个前提、去掉所考前提而不越沿。

7. 第 5b 项缺口：原列三类均属实。hout 反例只在独审本机 Scratch，不在提交；core_hit_in_closed_window 去衰竭、去回复只有脚本实例；没有直接对 T2 陈述的去假设反例。按票面对全部形式前提的字面口径，还不能漏掉 T3 的 hK、二次窗口 hquad、纯组合落核 hcross、等变引理的 0 < a 等辅助前提，应用稿已明确这些未系统覆盖。

8. 第 6b 项来源：草稿写法不过宽。wit_fixed_inertia_needs_outward_velocity 只断言前缀 [2, 1]、cap = 0 的延拓满足 x 2 ≤ 0。取 onset = 1、向上方向、上沿 0 的合法核即可说明去掉外向末步速度后所需对抗延拓不成立，但草稿没有把这一手给判例写成一般定理，处理正确。

9. 第 4 项来源：确认。#2322 裁定文件 formal_math/evidence/2322-fable-rulings/RULINGS.md 第 7.2 节，在提交 2f8a1ea197ff2678f8189acb8529e572ebd4a77c 上明确给出二次不等式、M 与 a ≤ t ≤ a + M。主干三条越沿定理只有存在性，时间上界由本票 crossing_in_quadratic_window 补，来源与分工均属实。

10. 第 7 项来源：ENV_AXIOM 说法属实。Main.lean 第 138、139 行直接检查 axiomInfo，runner README 第 7 步列 ENV_AXIOM。依赖闭包没有登记的结论谓词清单或现成机检，两份报告各自使用代理模块口径且结果一致，草稿已如实限定，不能据此宣称门禁 14 全过。SymUnimodalBarGroupHyp 只有正缩放，应用稿也将含平移的正仿射列为未交付。

11. 「留给后续」承接：#2598 正文第 6 项确为十六道机械门禁现状登记，门禁闭包一项指向正确。其余缺口没有现成承接票，写未排期或另裁比虚构票号正确。应用稿已把各项未决部分列入后续，没有把研究问题写成已立项。

12. 篇幅：原稿明显超过两屏。已压缩第 1、2、5a、6b 项的重复描述与第 7 项表格，并缩短新增限定，应用稿净短于原稿。所有全限定名、前提与未决项仍保留。

## 清单外观察

1. PR 第一轮独审观察 3 把 crossing_in_closed_window 也列为无内核前提实例，但 wit_dynamicsHypBundle_sat 在 consolActiveAgreement 上同时给出该定理所需 he、hp，取 budget = thrustBudget 即可。应用稿没有把这条误记为缺口。
2. 复核报告已算得 caseFPath 在 t = 4、s = 3 的 (3, 4] 上第三条界也失效。原稿只写空区间，容易把「入库定理覆盖范围」误读成「同一手给路径只能在空区间失效」，应用稿已区分二者。
3. 任务要求不编译 Lean，本次未启动 lake。结论依据为指定提交上的陈述、票据讨论、来源文件与脚本化文本核对，不新增编译背书。

## 未能独立复算的条目

1. 两组依赖闭包脚本不在仓内，本次未重跑，只核到两份报告采用各自代理口径且结果一致。草稿已明确这一证据边界。
2. DIF 峰值变体的 68.84a 线性规划读数未重跑，只核到票上评论与复核报告一致。该句归于后续研究，不影响已证三条 DEA 口径定理的类别。

以上两项不影响「改后可发布」。

## 完整替换清单
''')

for i, (position, old, new) in enumerate(replacements, 1):
    sections.append(f'''### 替换 {i}

位置：{position}

原句：

```text
{old}
```

替换句：

```text
{new}
```
''')

sections.append('''## 机器校验

replacements.json 只有 draft-2730.md 一个键，值为 13 个三元组。逐条在原草稿计数均为 1，按顺序应用后与 applied-draft-2730.md 完全相同。应用稿仍含 86 个已核实全限定名，无新增未核实名字，无破折号、课号行号引文或装饰性表情符号。

RESULT: DONE
''')

(root / 'REPORT.md').write_text('\n'.join(sections))
print('report_bytes', (root / 'REPORT.md').stat().st_size)
