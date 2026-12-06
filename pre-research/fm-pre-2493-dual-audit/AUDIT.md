# 票 #2493 双轨替换独立审计

## 一、总评

审计进行中。

## 二、R1 至 R9 逐项

### R1　支持（限清单内文件）

直接从固定 Git 对象取出 63 份内容逐字节比较，作者的基准源码及工具链、锁文件均相同；这不是对整棵 formal_math 的 955 个文件的比较。试验副本只改 4 份定义。新建空编译目录，仅链接指定缓存，以 Lean 4.36.0 和 warningAsError 重编 8 个研究模块。另跑公理枚举器：8 个研究模块加 4 个修改模块，按来源模块枚举每个 thmInfo，公开 713 条、私有 690 条，共 1,403 条，传递公理仅 propext、Quot.sound、Classical.choice。13 份代码（含审计器）去注后的禁词扫描零命中。见 logs/inputs.log、logs/research.log、logs/axioms.log。这不是对所有导入库逐声明做卫生扫描。

### R2　支持但须加限定

trial/Chan/Defs/Alt/Basic.lean 中 Seg 依次为 dir、range、source、entry、exit、entryInside、exitInside、directed。两份区间证书分别为 lo ≤ entry ≤ hi、lo ≤ exit ≤ hi；最后一份按上取 entry ≤ exit、按下取 exit ≤ entry，都允许相等。Base/Segment 的 toSeg 取首笔起分型极值、末笔止分型极值。parseSegments.go 只在输入方向和期望方向相等时透传，否则翻向并以凸包两端代价。未能核实这个分支对一切可达输入不可达；不能无条件说第 0 层保留实际价格。源索引与给定行情历史的同一性也须另证。

Level/Rule 的粗化保留整块范围和来源凸包，首 entry 与末 exit 原样上载。F1 严格升取上、严格降取下、相等取首段方向；F2 同样比较但平端取 none；F0 用 ≤ 固定平端向上。PartADesign:70 至 125 的保序嵌入、对偶交换和 F0 平端镜像反例已重编。F0 的保序性由序嵌入反映 ≤ 直接推出，文件没有单列该定理。包装与扩展结构逐字段互逆。30 段见证中，首向段表接受规范切点 [0,4]，净向段表不接受，却接受 [0,7]；首向在终点 7 的 rank 为 none，故不能配这个账本。BTC 上也有切点分叉。这排除了把两套计算的段表、切点混用，不排除保留一套塔和起笔语义、只改变价格证书的设计。乙方案签名代价是静态引用计数，不是任何实现都必改的下界。

### R4　支持但须加限定

PartB1DivFrame:326、339 的全层端价结论只要 stages? 实现成功，适用于任意规则及已实现各层含顶层，绑定的是基底段表中记录的 entry、exit。要绑定历史 h，:363、735 另要求 HistoryBoundContig：来源跨度两两按时序、相邻跨度不漏一个原始点，每段在历史内、闭跨度极值等于 range、真实首尾价格各等于记录的端价。这是新的基底充分条件，原 DivFrame.observed 已要求同表与同历史的价格和极值、chronological 已要求次序，但不要求相邻段之间无遗漏。若漏点中有越界极值，合并后的历史极值不能从两个子段凸包得到。

复核此前 AuditFrame.frame_iff 与本轮 :40 的同一充要式：固定段表能装帧，当且仅当时序成立且每段有与指定历史端点及极值相符的有向证书。双轨给出方向相容证书，无间断绑定使该充要条件在粗化下传递。充分性构造明确取 marks=[0]、completed=[]、centers=[]、opened=none，closingDir? 返回当层 Seg.dir；:735 只保证 f.stage.steps=st.items，不保证 f.stage.marks=marks、收笔函数等于塔的收笔函数或含实际完成块。故可以说逆向端价障碍消失，不能说已构出规范切点、非空账本和背驰信号的完整连接。A6（33 段）、A7（36 段）、D4（5 段）及 BTC 的逐层存在定理独立重编通过。BTC 有 126 条样本段，hBTC 是按每段 [entry,lo,hi,exit] 构造的 504 点历史，不是原始逐分钟成交时序。

