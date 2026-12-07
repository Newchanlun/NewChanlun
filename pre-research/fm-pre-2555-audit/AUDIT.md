# #2555 独立核验

审阅人 gpt-6.2-astra。开工查询远端 main 为 c2b2586c5504c5f022fa0bc1ef8d35e4e87c0ca6。与作者 f6012b17cb9b1f208b95c1fd444daa80a5776e47 比较，formal_math/Chan/Defs 整个子树无 diff，含 Signal、Level、Dynamics。仅导出 formal_math、博文正本与引文规则。逐字节对照本机五份 Lean、报告及运行脚本与镜像 c69c700f105b4ad04398fdc94cb7c31ca4ee0484，均相同。

## 2. 主干等价的范围
C1 起笔，C2 收笔，C3 净价（平端无值），C4 起收一致，C5 起价一致，C6 收价一致，C7 三者一致。交集不满足时无值。C8 专属连接处，删除 connector.dir = closing，保留范围内有实段且同一 i 上 judge 为真、两枢严格分离、离开段方向和出界等门。五个等价定理分别对应一类点（收、起）、震荡点（起）、确认买与确认卖（触边起、后继起）、活性（起且保留路径严格不等）。逐项对读，参数取这些值时未改其余语义；活性的在列存在与 Fin 下标存在可互换。非主干组合不在五个等价定理结论内。

## 1. 字节、编译与公理
七份源码 SHA-256 逐项与报告相符，见 logs/sha256.txt。Lean 4.36.0，依赖源码取自开工时 main，使用作者指定的两项严格编译参数。Defs、Cases、Structure、Reachability、Consistency 及两份 #2320 起点文件逐个退出 0。七份源码五种禁词均为零。Defs 无 set_option；Cases、Structure、两份起点只设 maxRecDepth 32768、maxHeartbeats 3000000；Reachability、Consistency 后者改为 4000000。对七文件直接声明的 66 个公开 theorem 重做 #print axioms，AllAxioms.lean 退出 0，每项的原始输出在 logs/AllAxioms.log。依赖限于 propext、Classical.choice、Quot.sound 的子集。报告 8.3 写 Audit2320.reachableFirstPoint，但起点文件中无这个名字；实际是 Audit2320Trend.flipReachable 与 canon，不能把不存在的名字报为通过。既有 86 段例用 seeded + requireEntry，不是默认参数。

## 5. 同向与接缝
任意线序 P、BlockRule、base : AltSeq P、t : LevelTower r .firstSegment base，成功用 cert 在 n+1 层提取 d。对有效 i，存在实际 cuts[n] 行，给出严格递增且有界的两端，起笔对应底层 row[i]，收笔对应 row[i+1] 减一，二者相等当且仅当两切点差为奇数。对 i+1 仍有效，前收等于后起的 flip。均不要求规范塔、共端、价格单调。交替来自 AltSeq.alternating 的相邻 IsChain，不是对上层段再假设交替。O1 是单个 CutRow 的上层起笔交替当且仅当非末块奇长；O2 是底层非空奇长切片首末同向的单向蕴含。新定理把底层两端绑定至塔和信号账本，补反向、末块以及跨块收起接缝；不是重复 O1。

## 6. 奇数块
主干 sameLevelRule 0 noCapRule，三段价格 10,20,5,10：上、上、无。默认 carryNine，20,25,10,14,11,18,16 的头五段：上、上、下。两个 ValidDecomp 和 IsCanonical 均真。起收相同不推出净价同向。

## 8. 镜像
IsDualDecomp 要求 depth、marks、origin 相同，steps 逐段 dual，centers 逐个 dual，completed 的首尾与各中心列表对偶匹配，closingDir? 逐下标翻转。不要求相同的整份规则或可任意挑一对分解。七个读取器对此等变；震荡另需触边 reader 等变，一类点需对应 reader 等变且 judge 在对偶中枢及相同 i、j 上同值，C8 无连接 reader 前提。平端落入 else 并固定取上，是两分支实现的自然反例，没有查到它是此前正式提案。被排除的是不随镜像翻转的平端固定偏置，不是 C1 至 C8，更不是一切会给平端定向的规则。

## 10、13. 新的规范反例与整窗候选
Seeded.lean 给出 37 段一般 AltSeq，深度 1 两个主干参数 seeded/afterNine/mayIncludeFirst/searchLead 真、假均 ValidDecomp、IsCanonical 为真，从 ofTowerStage? 取出。底层行 0,3,6,9,12,20,23,26,34,37，第二行 0,37。两例同一恒真 judge、买侧 cut=9：C1 真，C2 假，C3 至 C7 假，C8 真，C9 假。连接 3、4 的整窗入口 1276、出口 1300，净上与下跌趋势相反。两组此前未核实的规范塔可达性因而补齐。该例有退化与跳空，不把它当连续行情。

C9 在保留 C8 其余条件下，额外比较 steps[prev.stop].entry 与 steps[z.start-1].exit，要求严格同 closing；平端拒绝。33 段的枢 [0,3)、[5,8)，实际有两个连接段 3、4，分别 448 至 320、320 至 200，不是一个。49 段的枢 [0,4)、[6,9)，连接 4、5 分别 440 至 441、441 至 210。Probe.twoWindows 内核核定 C1 到 C9：33 段 假真真假假真假真真；49 段 真假真假真假假真真。力度都是恒真，不是这两条价格路径的 divJudge 已经通过。窗口同向时 C8、C9 不因该门分歧；反向或平端且 C8 其余门通过时才分歧。K-4 固定力度窗，不固定方向门。#2556 独审关于整段与末段的分歧是同构的提问，不是本题额外正文证据。
