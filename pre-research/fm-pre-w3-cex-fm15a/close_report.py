from pathlib import Path
from collections import Counter
import json, re
root = Path(__file__).resolve().parent
report = root/"REPORT.md"
s = report.read_text()
assert "## 3." not in s
assert len(re.findall(r"^\| \x60", s, re.M)) == 18
s=re.sub(r"其中存在满足行前提的取值 ([\d,]+)",r"其中 \1 座塔存在满足全部行前提的取值",s)
s=s.replace("只共边界，按右开语义不交。","端点相接，按右开语义不交。")
s=s.replace("每个输入都检查该陈述的全部有效索引或等价的有限判据。","行内及层间索引在每个结构上另外穷尽，等价归约见第 5 节。")
def code(name):
    return "\x60\x60\x60lean\n" + (root/name).read_text().rstrip() + "\n\x60\x60\x60\n"
s+="""

## 3. 须改 2 条，须删 0 条

两条均因阻断条件 (c) 退回。18 条原式在界内都没有反例；问题是两条深度公式算的不是票面所指的级。基线 \x60formal_math/Chan/Defs/Level/Tower.lean:17–28,34–38,71–80\x60 给出对应关系：底层是原始段，首行调用一次 \x60Stage.ascend\x60；\x60LevelTower.closingDir?\x60 在深度 0 读底层，在深度 \x60r+1\x60 读 \x60cuts[r]?\x60。仅就任意 \x60NestedCuts\x60 计算行号时，原来的两条界仍有意义，但都少数了第一次粗化。

**最小区别实例。** 一个原始段，唯一切点行是 [0,1]。该行有一个非空块；原 \x60ThreeFold\x60 因没有相邻行而成立。原数量界和原深度界都给出 1 ≤ 1。直接把指数改为真实深度 1 却没有添首行条件，便分别要求 1 ≤ 0 和 3 ≤ 1。这个实例反驳的是“只改指数就够”，不是原来的弱不等式。以下整段已由 Lean 的 \x60decide\x60 编译通过：

"""
s+=code("Counterexample.lean")
s+="""
**完整替换签名。** 保留原辅助定义。相邻行的 \x60ThreeFold\x60 用于归纳步；\x60h0\x60 只管首行，要求每个半开块至少含三个原始单位段。取不到首行时不凭空加覆盖要求。两式均在原命名空间针对原辅助定义通过类型检查，并在原枚举范围内另验了新判据。

"""
s+=code("replacement-body.txt")
s+="""
\x60threeFold_blocks_pow_le\x60 现在给出第 \x60r+1\x60 级块数的整数商界。\x60threeFold_depth_bound\x60 现在对该级确有块时给出相应的原始段数下界。非空前提不能降成“有这一行”：单切点行有行无块，可以重复任意多次。相邻两行间的 \x60threeFold_blocks_mul_le\x60 本来就不负责首行与底层的关系，可以原样冻结。

**新前提也有非空实例。** 取 27 个原始段，三行切点分别为 [0,3,6,9,12,15,18,21,24,27]、[0,9,18,27]、[0,27]。三行分别有 9、3、1 个块，顶行是下标 2、实际深度 3，两条替换结论均取等。\x60Witnesses.lean\x60 用 \x60decide\x60 同时核过首行条件、相邻行条件、顶行取值、非空性及两个等号。

## 4. 遗漏

甲 1 无遗漏：\x60nestedCuts_laminar\x60 直接对各行所有半开块断言主干的 \x60Laminar\x60。甲 2 无遗漏：\x60multiAddress_some_iff\x60 给出块号与覆盖的双向关系，\x60blocksOf_unique_cover\x60 排除第二个块号，\x60multiAddress_none_iff\x60 处理没有覆盖的位置；合法切点行可局部起步，故不应要求每个位置在每行都有地址。

甲 3 唯一遗漏是从原始段到首行的三段条件及随之而来的正确深度界。原稿没有给出第 1 级的 \x60块数 ≤ n / 3\x60；行间乘三不等式只负责后续各级。两条替换签名合上这一缺口，不需要另立覆盖整个底层的前提。

## 5. 观察

**穷举覆盖。** 主干要求一行切点非空，允许单切点、非零起点、未覆盖尾部，也允许塔没有行或相邻行相等。\x60Enumerate.lean\x60 从 0 至 n 的非空子序列生成首行，以每个下行的非空子序列生成上行。每个切点子集只有一种严格递增排列；构造时 Lean 再决定非空、严格递增、有界及相邻行嵌套证书。给定 n，令 m=n+1，单行数为 2^m−1。在行数恰为 h 时（h≥1），每个切点只需指定它从底部连续出现了几行，故有 (h+1)^m−h^m 种；减项排除了空顶行。0 至 3 行的总数为 4^m。每个 n 的实际访问数都与此独立公式相等，详见 \x60enum-01.log\x60 至 \x60enum-18.log\x60。

**可判定版本。** \x60Predicates.lean\x60 调用原版 \x60blocksOf\x60、\x60allBlocks\x60、\x60Laminar\x60 与 \x60MultiAddress\x60，不调用草稿的占位定理。第 6、7 条的自然数位置检查到 n+1，所有更大位置因块右端不超过 n 而等价；第 6 条遍历全部能返回 some 并覆盖该位置的有序下标对。含行号、块号的蕴含只需检查满足 some 前提的取值；两个 iff 还检查越界得到的结果。第 12 条检查每个有限位置、所有有效块号、首个越界号，以及算法实际返回的号；行与块的存在量词由相应下标的查询结果确定。第 13 条按有行无块和无此行区分两层 Option。第 14 条遍历所有有序位置对，第 15 条从每个有地址的上行向下遍历到首行。最后三条枚举全部塔，先判定原 \x60ThreeFold\x60，仅在成立时检验结论；对替换式再另外判定首行宽度。

**前提和方向。** \x60Witnesses.lean\x60 的同一座塔给出表中甲 1、甲 2 的具体取值：n=5，低、中、高三行分别为 [1,2,4,5]、[1,4,5]、[1,5]。第 8、10、15 条用 r=0、s=2；第 10 条可取低块 [2,4)、高块 [1,5)，反向包含为假。第 6 条用 i=3、k=k′=1、b=b′=(2,4)；第 12 条取 i=3、r=0、k=1，第 13 条取 i=0、r=0，第 14 条取 i=1、j=4、r=0，第 15 条取 i=3、s=2、k=0。另取 n=6、行 [1,3] 可以在 Fin 6 内分别命中未覆盖前缀、左端、右开端点及其后缀。

原 \x60ThreeFold\x60 在 n=9 时有 4,760 座两行均有块的二行塔，三行均有块的三行塔恰有 1 座：[0,1,…,9]、[0,3,6,9]、[0,9]。第 16 条取 r=1、下行为中行、上行为顶行；第 17、18 条取 r=2、顶行为 [0,9]，都实际命中前提并取等。相反，重复两行 [0,1] 保持层状性但不满足三倍条件。这里“前提不可满足”没有命中任何一条。

**三个辅助定义。** \x60blocksOf\x60 将相邻切点依次配对，本身不编码开闭，谓词以 \x60lo ≤ i ∧ i < hi\x60 解读。\x60allBlocks\x60 保留所有行及重复块，主干 \x60Laminar\x60 允许相等块彼此包含，正合题意。\x60ThreeFold\x60 的计数方向正确：检查上行块所包含的下行块数，既不要求所有下行块都被上行选走，也不对未覆盖前缀、尾部强加分组。它没有检查首行块内有几个原始段，不能单独代表所有级的三段条件。

**主干重合与命名。** 在指定基线的 \x60formal_math/\x60 中，没有找到可直接替代这 18 条的 Chan 专用全称定理。第 11 条是钉选标准库的 \x60List.length_map\x60 直接实例，\x60List.length_map _\x60 已实际按原签名核过；六个裸战术均失败，并不表示这条需要另写归纳。第 1 条的等式已在 \x60CleanSplitUpper.lean:231\x60 以局部 \x60have hzlen\x60 出现，依据是 \x60List.length_zip\x60 和 \x60List.length_tail\x60，局部证明没有可引用的独立全名。第 12、13 条可复用 \x60List.getElem?_map\x60、\x60List.findIdx?_eq_some_iff_getElem\x60 和 \x60List.findIdx?_eq_none_iff\x60。前一个 some 刻画带有“此前都未命中”，原式要用单行不交性消掉这项；不能只把当前块满足判据当作首个命中。以上通用名称均经 \x60#check\x60。

票中提到的 \x60Chan.Proofs.CanonicalTower.cutChain_eq_of_marks\x60 与 \x60Chan.Proofs.CanonicalTower.nestedCuts_eq_of_map_marks\x60 判对象相等。\x60Chan.Proofs.CanonicalTower.Fit.nest\x60 只给相邻行嵌套，不能直接代替第 8 条跨任意行的传递性。\x60ChanTest.Closeout2320Regressions.w7_empty_and_reversed_blocks\x60 和 \x60ChanTest.Closeout2320Regressions.w6_non_zero_anchored_nested\x60 是具体见证。\x60Chan.Proofs.DirectionReadersStructure.min_base_len_block_three\x60 仅在带提取证书和 \x60RowMin\x60 的塔上处理深度 1，与第 18 条相邻而非同题。上述项目名称均已在该基线编译后 \x60#check\x60，输出分别在 \x60references.log\x60 和 \x60project-references.log\x60。

第 10 条名字 \x60upper_block_union_of_lower\x60 容易被读成“高块等于若干低块之并”；签名实际只排除相交而不包含。甲 1 要求的是层状性，不是写出并集等式，这条作为辅助可以冻结。第 1、11 条都是结构恒等式，不是因前提矛盾得出的空结论。

**结论：可冻结 16 条，须改 2 条，须删 0 条。** 两条替换仅核签名、有界输入与具体见证，没有提交一般性证明。
"""
report.write_text(s)
