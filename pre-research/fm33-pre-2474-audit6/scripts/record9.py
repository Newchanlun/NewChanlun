from report import done
from pathlib import Path as P
done(9,'支持但须加限定','当前主干干净应用，锁 5/0/31；文档至少两处把坐标或时钟说错。',"""在 10a716ed31bc2134305d66f6c89575d5a1a89ca7 的 git archive 中，git apply --check 后实际应用，Segment.lean 与作者给的整文件 cmp 相等。单文件补丁不含语句锁或台账。用固定版 verification/auditor 源码在独审目录构建 fm_audit，枚举此检出的 60 个内容模块（evidence/manifest.json），在本次全量重编的 olean 上执行 env，60 模块 green，无 finding、零构建告警；见 logs/patched-build.log、logs/auditor-build.log。scripts/locks.py 按受信 runner/run.py:2463 的序列化规则与检出自带的锁逐名逐值比，旧 3,424，新 3,455；下列是实测锁，不是比较源码行数。

```text
"""+P('logs/lock-summary.log').read_text().split('重算 3455\n')[1].strip()+"""
```

**文档串。** scripts/docs.py 以实际声明绑定文档，逐项列在 logs/docs.log。47 次旧引文出现按次序、含前导空格及结束符的内容、所附声明均相同（包括 walk）。071:38 和 079:58 仍说明 nextSegment 的指定起点和候选；065:48 仍说明旧 walk 的三笔下限。旧引文仍在本来的议题下，不能把保存原文误认为原文也指定了新增调度、编辑和并列参数。以下按文档串内各句的含义核实：

|声明|核实结果|
|:--|:--|
|BreakConfirmRule|无缺口主路径先撤回，再判标准列转折或并列破 base，成立。“其余配置沿用原始首笔终点突破”仅对走旧观察器的无缺口 thirdPenBreaksFirst 臂成立。anyThreePens 的后两笔不越顶门也限无缺口，有缺口仍看双信号。把合成的新规则笼统标成“正文”过强。|
|PivotRule|指定起点、奇数枚举、首次前缀同刻取短及非主顺序成立。extremeVertex 的新极值门只筛确认候选，开放回退不查此门。|
|SegRuleConfig、SegRuleConfig.main|配置是二元组，各分支由它分派，并非四个可独立设置的开关；列出的主配置走法与实现相符。|
|FeatureElem、featureSeq|特征索引按当前工作列计，合并保留端头归属；zipIdx offset 后过滤反向笔不打乱次序。最终原坐标由 walkMain 的 pos 恢复，不是 featureSeq 自行恢复。|
|observeBreak|两栈、旧的先撤回、第二种不必回补成立。无缺口并非只要破 base 即确认，还要是反向笔，且 turned 或起价并列。|
|observeBreakMain|两个分支的同笔先后次序和不要求补缺口成立。精确定义是反向且“转折已锁存 **或** 起价并列且破 base”，不是对任意畸形栈无条件执行“起价相等只能看 base”；闭式读法的入口条件见 R5。081:20 是读者所写，:22、:24 是作者认可；归属正确，例子不等于全部算法原句。|
|segmentBreak|先分侧、左末及新首判缺口、旧臂分派成立；还需后侧前三笔方向、共交与 leftTip 突破门。|
|splicePen?|保起换止、异类分型和间隔检查成立。**“原始首 K 线间隔至少 3”错误**：比较 LocalFractal.first，计合并后序列，不是原始 K 线下标。对照 Fractal.lean:35 至 47、54 至 56。应说“两分型在合并 K 线序列上的首下标相差至少 3”。|
|markFirstAbsorb|从指定游标记最后符合侧向或等价的反向笔，遇确认停止；生产调用初始 i=1、last=0，返回后侧全列的零基偏移。079:60 只证具体并入。|
|editConfirmOnce|从 j 起取 a、夹笔、b，用 a.contains b，拼接**成功**才净删 2，失败原样；次数至多一次，无递归吞并。函数为定位 j 而递归仍属正常。079:64 是实图例，不是等边或次数公理。|
|atTimeMain|该前缀中取较短合格候选，元组的第 1、2、4、5 项说明正确。**第 3 项实际是 rest.length，即本前缀的后侧末笔下标**。只有胜者第一次确认的最短前缀上才是确认时刻；裸函数随意给更长前缀不成立。scripts/Clock.lean 在同一链取 6、8 笔时段长都为 3，返回下标分别为 2、4，内核通过（logs/clock-check.exit）。宇宙多态成立。|
|nextSegment|两种竞序、指定起点而非全局极值、最长合法开放回退均符实现。单次调用只出一段，不承载后续工作列编辑。|
|segmentTrace、walkMain|确认消费至少三工作笔，开放行无后继；按 pos 投回、原切片不成则跳过、非主走旧 walk 均成立。第一种且编辑条件成立才传约化余列，不是每次确认都要并两笔。|

**§5.6 台账逐句。** 建议稿不是补丁已改文件。

* B-6 第一部分的“笔表加起点、标准特征判缺口、分界两侧不跨界”支持。第二部分的竞序、第一种两种基准、原切片重建是实现事实；“确认后执行两项并入”须改为“第一种确认后按条件尝试两项并入”；复用的是基本单向 contains，特征列取其对称闭包。三非主结果不变获 R2 支持，anyThreePens 无缺口不一定调用 observeBreak。K 线跳空处理是项目选择，064:26 另列突然逆势缺口当段，故不能说是原文唯一法。字面靶 b6_case1IgnoreBoundaryBanEquivLiteral 确只比较受限情形下同一原分界位置有无顶分型（PenAndSegment.lean:294 至 298）。最后的“已裁”只能在正式裁定合入后登记。
* B-9 第一部分的主配置先后次序正确；非主是保留原来的**各自路径**，不是每个输入都进 observeBreak。切点、实际包络、标准化端点三对象有别。两个 standardized…Literal 量化字面段/笔，不调用 segmentTrace；其反例不能当主线断链证据。对 :631 改称独立字面模型合实，segTakeThroughNewExtreme 包含首根创新极值笔而后截停；这个模型在多个字面靶间可共享，但与主线不同。见 OrderAndCenter.lean 的同名定义及 :857 起。
* B-2 第一部分把否证收回编码 071:32 的字面模型，不推给主线，支持。三段共交、相邻同向笔重叠按数据判定，不保证任意输入恒真；b2_upTripleNoBreakPriorLow 的充分条件还含相连、方向为上/下/上（OrderAndCenter.lean:470），并非裸价格不等式。建议 :90、:99 若改，也应保留对象与这些前提，不能声称本补丁已证明主线有字面反例。""")
