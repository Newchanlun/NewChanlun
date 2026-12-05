# 票 #2476 收尾研究报告：九段与级别递归、升级在上一层的表示及两种升级判据

> 对应议题：`Newchanlun/NewChanlun#2476`
> 基准主干提交：`d30836a667445adfa75ea4193db4a38af032f03f`
> 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/`
> 状态：骨架已建立，正在补齐 G 项定理与枚举并重做全量无告警构建与公理核验。

## 一、结论汇总

1. **A 项（旧教义候选 `dropRule`）**：已按 `.chanlun/definitions/zhongshu.md` §4.4 至 §4.7 实现为 `BlockRule`（`ChanExplore/DropNine.lean`），并证明其满足规则级唯一占优、合法块至少三段、顶层 0 规范塔存在且唯一，以及 `InterfaceLaws` 全部五项（`contracts`、`seeded`、`orderInvariant`、`mirrorInvariant`、`stable`）。
2. **B 项（候选性质表与正文判例）**：四个候选中，`carryNineRule CarryNineParams.default`、`regroupRule`、`dropRule` 均通过全部 8 项结构性质；`splitNineRule` 满足其中 7 项，仅在末窗不成核时违背 `InterfaceLaws.seeded`（反例见 `k3dWitness`）。四个原文引处按四步核对后均未给出可唯一确定全段端点的数字序列，故不造数；`057:32` 与 `057:42` 已在原文硬数值约束（`z1.core.lo = 4087` 且 `s5.range.hi ≤ 4077`）下证出全称符号定理 `lesson57_not_nine_extension`（第 56 段脱离核，不走九段同核通道）；其余三处作定性对照。
3. **C 项（第 0 层及以上关系）**：已证无九段窗口时四候选全塔（所有层）完全相等（`c_noNine_tower_all_four_eq`），洁净九段域上 `split`/`regroup`/`drop` 全塔完全相等（`c_clean_tower_all_levels_eq`）；并给出全部 6 对候选在第 1 层切点行（`cuts[1]?`）上的最短分歧内核见证（13 段与 15 段）。
4. **D 项（两种升级判据的一致域）**：已形式化「按定义构造」（`ConstructiveUpgrade`）与「按延续定理排除」（`ExpansionPairWindow` 与 `Path2Window`），证明算术下界、两个方向的充分条件定理与双向最短分歧见证（7 段与 9 段），并给出多域全枚举下的不一致比例。
5. **E 项（途径二扩展在上层的表示）**：已证途径二块长至少为 7（`e_path2_min_len_seven`），故把所有途径二一律拆成 3 块必然违背 `MinThree` 与 `seeded`（`e_no_minThree_triSplit_of_lt_nine`）；给出正面二段候选 `expandTwoRule`（8 项性质全部已证）与反面三段候选 `expandThreeRule`（证伪 `MinThree`、`seeded`、`stable`）。
6. **F 项（枚举范围）**：主体对比与 D 项全枚举覆盖 `0..5`（6 至 8 段）、`0..4`（9 至 14 段）、`0..5`（9 至 13 段）、`0..6`（9 至 11 段），辅以 `vmax = 6`（12 至 16 段）定向搜证，累计 279,309,534 条交替共端序列，并用 155 条样本与 Lean 内核逐条对拍零分歧。
7. **G 项（偶数长块与第 1 层方向交替）**：待本次补做 Lean 定理、最短见证与枚举统计后填入。

## 二、`dropRule` 的条文对照表与所做选择

（待补充完整对照表与全部设计选择。）

## 三、候选性质表

（待补充完整性质表与四处原文四步核对与定性/符号对照表。）

## 四、每条定理的陈述原文

（待全量构建与 G 项补齐后，从源码精确提取逐字陈述填入。）

## 五、C、D、E、F、G 各项

（待逐节展开填入。）

## 六、没做完或证不出的

（待收尾阶段按真实核验结果如实列出。）

## 七、产物清单与 sha256、`Chan/Defs` 摘要对比、公理日志与构建日志位置、镜像提交 SHA

（待重跑完整无告警构建、公理核验、卫生扫描与 `Chan/Defs` 摘要对比后填入。）
