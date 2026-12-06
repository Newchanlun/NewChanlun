from report import done
from statements import sigs
from pathlib import Path as P
lem=P('scripts/Integration.lean').read_text()
done(10,'支持但须加限定','两引理同源码双边通过；非法笔表有同向相邻段，先后不构成证明依赖。',"""**复用的是 #2500 提供的那张笔表，不是自造另一反例。** 从 fm-pre-2500-design-audit/scripts/TraceCounter.lean 取原顶点 [9,5,8,4,12,5,9,7,11,4,6,1]、原取笔函数及对下标 4 的 moveHead。scripts/Counter.lean 在 #2500 终态叠加本步后以内核验出：每个元素仍为合法 Pen，但整个列表不共端；起点 0 输出两条 Segment，半开切片 [0,3)、[8,11)，方向都是下。中间不是连续原切片。parseSegments 的输出方向却是下、上，入口的方向整形不能当作原轨迹本来交替。见 logs/counter.log、logs/counter.exit。

主配置的已证版本如下，非主则只需 cfg ≠ .main：我用旧版证明里的 ofBreak、next_spec、walk_ok，将后两者限制在非主分支，得到任意笔表和任意起点的 nonmain_alternates，三个配置一次覆盖；见 scripts/Arms.lean、logs/arms.exit。
    
"""+sigs('patched_main_wellformed')+"""

**原封不动直接叠加会坏在哪里。** scripts/init.sh 把指定 bridge-new 复制到 build/bridge/formal_math 与 build/combo/formal_math。第六步补丁在当前主干可直接应用，但在 #2500 终态不能原样 git apply（logs/init.log，第 254 行附近的 hunk）。三方对照只有同一个插入缝：#2474 的局部 walkMain 和 #2500 的顶层 alternateRanges_ends_inside。先接完 where 内的 walkMain，再放顶层声明；scripts/overlay.py 保留双方代码。#2500 的 Segment.toSeg、alternateRanges、parseSegments.go 原样保留。

组合后原版 Chan/Proofs/RealEndpoints.lean 的**直接报错声明**有两个（logs/combo.log）：
1. 私有 next_spec，:94 至 103。unfold nextSegment 后不再是无条件 findSome? 加 orElse 的旧表达式；.main 新分派使 found、cases 等步骤对不上。walk_ok 调用这个引理，原证明链因此不可交付；编译器没有把 walk_ok 单列成第三个直接错误。
2. 公开 parse_records_exact，:186。无法把旧 walk_ok 得到的 walk 链改写成任意 cfg 的 segmentTrace 链，因为主配置走 walkMain。对原句而言还有上述实质反例，不能只修 tactic。ofBreak 的前门仍排除错误首方向；后面的价格、塔、背驰帧等部分没有因这两个错误而需要削弱陈述。

**解耦实编。** 用同一个 scripts/Integration.lean 在 bridge-new 和合并后的 Segment 上分别实编，均退出 0（logs/lemma-{bridge,combo}.exit）。下面是实际通过的全部源码。第一条允许任意传入方向与段列。第二条除链交替外，还要表头方向与 d 匹配；公开 parseSegments 正是用头段方向作 d。若直接传反方向，单元素链也交替，但其首方向会被改写。第二条证明复用 #2500 原 go_ok 的归纳，不展开任何选段步骤。

```lean
"""+lem.strip()+"""
```

作为下游验证，将组合副本 RealEndpoints 的整个 ParseExact 小节换成这两个引理，保留其它证明体与测试。全套 3,658 个构建任务成功，包含 ChanTest.Fm2500RealEndpoints（logs/combo-decoupled-all.log）。这是给定 bridge-new 的 61 个内容模块；其中缺当前主干的 Chan.Proofs.ScanLoopTight，并非将其删除。另将当前主干该文件在组合环境独立实编，退出 0（logs/combo-scan.exit）。完整实验源码在 scripts/Decoupled.lean；原模块开头对旧 parse_records_exact 的介绍属于应随拆分改掉的旧文案，不是新定理。

**两票的实际接缝。** 语义职责可解耦，不能照搬两个旧补丁文件。#2474 改 segmentBreak、nextSegment、segmentTrace 及辅助函数；#2500 改同一文件的端价投影和 parseSegments.go。Instance.lean 不需改源码。第六步文本补丁只带 Segment.lean，statement-lock.json、HISTORY.md、formalization.yaml 是落地时要同步的文件；B-9 的端点、包络、真实切段与字面否证必须合写，B-6、B-2 是本票的其它行。比对 #2500 独审 bridge-new-lock.json 给出的锁与组合受信审计输出（scripts/jointlocks.py、logs/jointlocks.log）：两票改动的锁**键名交集为空**。组合共 3,492 锁，对本票基准改 49、删 2、增 70；先 #2500 则再改 5、删 0、增 31，先 #2474 则再改 44、删 2、增 39。此数绑定实测组合，不要覆盖整份 JSON 或把锁数当作 CI 结论。

若 #2500 先落，#2474 要重定位上述补丁缝，按新端价出口更新自己的 M4 比较桥：旧 segLandParseSegments 只把 range/source 交 alternateRanges，不能直接证明现在的真实 entry/exit。保持 SegLand 的轨迹及有前提交替结论，在新基线上重算锁和 B-9。若 #2474 先落，#2500 保留已有 walkMain，接入终端转换，仅用这两个通用引理，不能带回旧 parse_records_exact；重算锁和 B-9，并复核任何依赖旧投影的桥。建议按证明职责拆分而非指定谁必须先合入，第六步本身没有完成任何一票的生产落地。""")
done(11,'支持但须加限定','S1、S5 需限定，S2、S4 支持，S3 不支持。',"""|句|结果|可直接采用的表述及依据|
|:--|:--|:--|
|S1|支持但须加限定|SegLand 在 4 张实图、5 个正文讨论的改图及 17 个派生回归格上全部符合各自期望；旧主配置仅 19/26，错在第 79 课五格和第 81 课两张 g。见 R4。|
|S2|支持|在给定的合法笔链与起点条件下四项均有一般定理，旧主配置的 12 笔反例否决已确认段的延拓稳定；稳定约束追加后的整链而非重新解析 K 线，确定性指足量燃料，精确前提及管线缺口见 R3、R8。|
|S3|不支持|判例或结构性质可淘汰具体旧规则，不能推出六组写法各自唯一。第 12 项两种门均通过 26 格及四证明；第 14 项只淘汰不复验的那种递归。区间包含有闭边界依据，双端严格在 SegLand 底仍缺四项一般证明。见 R5、R6、R8。|
|S4|支持|就四个公开入口的行为而言，非主三个配置在任意输入上逐点等于基准；定义体、文档和锁当然有修改。见 R2。|
|S5|支持但须加限定|在实核 origin/main 的 60 个既有内容模块上，本补丁零告警编过，受信语句锁改 5、删 0、增 31；不能外推为未合入的 #2500 证明也原样兼容。见 R9、R10。|""")
