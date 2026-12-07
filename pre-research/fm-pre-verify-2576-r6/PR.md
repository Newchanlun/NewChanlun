Refs #2570

## 概述

本 PR（角色 `proof`）完成票 #2570 的第一部分：将票 #2555（方向读取：连接段与触边段读起笔、收笔还是净价方向）的研究稿五份 Lean 文件（分支 `wip/fm-pre-research-mirror` 提交 `c69c700f105b4ad04398fdc94cb7c31ca4ee0484` 的 `Research2555/{Defs,Structure,Consistency,Reachability,Cases}.lean`，共 59 条公开定理与见证、33 条私有引理）与独审补证文件（提交 `30a8f191f565d5b55afc3a899ac11fb5007ebbc1` 的十四份补证文件与 `inventory/baseline/` 两份基线文件，共 30 条新增公开定理与见证、4 个 `DivFrame` 见证定义、22 条私有引理，以及 7 条基线定理与 1 条匿名 `example`）整理入库至 `formal_math/`，合计新增 12 个模块、4993 行、89 条公开定理与见证（另含 4 个 `DivFrame` 见证定义）、25 条私有引理。本 PR 不改动 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、lakefile、清单或工具链文件。票 #2570 第二部分（`decl`：受锁声明文档串与台账登记）不在本 PR 范围。

入库文档串按 #2555 结论评论（https://github.com/Newchanlun/NewChanlun/issues/2555#issuecomment-7470586337 ）与独审 `AUDIT.md` 订正表口径撰写，并经第一轮核验返修校准：对 C1 至 C9 不写淘汰或唯一幸存；连接段与触边段写明原文未定、并列登记；离开段保留收笔写明为 #2320 裁定四既有裁定；研究稿三个数字化算例及 `Fm2555MatrixAndExtraWitnesses.extra_negativeCases` 反侧全假检查均写明价格、侧别与切点为构造选择、不是原文实例复算、仅作回归，且 `tower033_cn` 合法但非规范塔；56 段极性错配见证写明价表 `hPol` 与粗段端价并非同一历史，只称函数输入上的极性错配。

## 文件清单、声明数与构建性能读数

下表按平台列出；两个平台的运行来源如下。
- OrbStack Linux 沙箱 `lake build` 耗时取自头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`（基线 `92813154b5a82427a9604cb2ee24a1e4dbe33925`）的完整七步日志 `gate.log`。Linux 表内 12 个新增模块最高耗时在该头为 16 秒，首轮头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 为 17 秒。两次完整构建日志中的最高单模块耗时分别为 27 秒和 28 秒，均为 `ChanExplore.PenBudgetExhaustive`。Linux 日志不含单模块 RSS。
- macOS 在返修工作区编译（提交前，本机日志不记录运行头），耗时最高 14.30 秒，MaxRSS 最高 1938.9 MiB，来自不同模块；macOS 内存读数不作为 Linux 峰值内存保证。

| 主干路径 | 命名空间 | 行数 | 公开定理与见证 | 私有引理 | Linux 沙箱 `lake build` 耗时 | macOS 独立 `lean` 耗时 | macOS 独立 `lean` MaxRSS |
|---|---|---:|---:|---:|---:|---:|---:|
| `formal_math/Chan/Proofs/DirectionReadersDefs.lean` | `Chan.Proofs.DirectionReadersDefs` | 399 | 7 | 0 | 2.4s | 2.24s | 828.5 MiB |
| `formal_math/Chan/Proofs/DirectionReadersStructure.lean` | `Chan.Proofs.DirectionReadersStructure` | 1255 | 28 | 19 | 1.8s | 1.79s | 969.3 MiB |
| `formal_math/Chan/Proofs/DirectionReadersReachability.lean` | `Chan.Proofs.DirectionReadersReachability` | 855 | 6 | 6 | 1.5s | 1.63s | 915.8 MiB |
| `formal_math/Chan/Proofs/DirectionReadersCoupling.lean` | `Chan.Proofs.DirectionReadersCoupling` | 304 | 8 | 0 | 2.1s | 2.07s | 838.0 MiB |
| `formal_math/ChanTest/Fm2555StructureWitnesses.lean` | `ChanTest.Fm2555StructureWitnesses` | 474 | 7 | 0 | 1.1s | 1.25s | 848.6 MiB |
| `formal_math/ChanTest/Fm2555OscReachabilityWitnesses.lean` | `ChanTest.Fm2555OscReachabilityWitnesses` | 225 | 5 | 0 | 3.4s | 3.13s | 1091.9 MiB |
| `formal_math/ChanTest/Fm2555TrendReachabilityWitnesses.lean` | `ChanTest.Fm2555TrendReachabilityWitnesses` | 375 | 7 | 0 | 16s | 14.30s | 1861.3 MiB |
| `formal_math/ChanTest/Fm2555CasesWitnesses.lean` | `ChanTest.Fm2555CasesWitnesses` | 206 | 3 | 0 | 1.5s | 1.57s | 847.7 MiB |
| `formal_math/ChanTest/Fm2555CouplingWitnesses.lean` | `ChanTest.Fm2555CouplingWitnesses` | 324 | 4 | 0 | 10s | 8.32s | 1938.9 MiB |
| `formal_math/ChanTest/Fm2555MatrixAndExtraWitnesses.lean` | `ChanTest.Fm2555MatrixAndExtraWitnesses` | 156 | 7 | 0 | 1.7s | 1.85s | 1038.5 MiB |
| `formal_math/ChanTest/Fm2555BridgeFramesWitnesses.lean` | `ChanTest.Fm2555BridgeFramesWitnesses` | 251 | 4 | 0 | 6.8s | 6.54s | 1726.2 MiB |
| `formal_math/ChanTest/Fm2555JoinedFrameWitnesses.lean` | `ChanTest.Fm2555JoinedFrameWitnesses` | 169 | 3 | 0 | 10s | 8.44s | 1707.6 MiB |
| **合计** | **12 个新增模块** | **4993** | **89** | **25** | **最高 16s** | **最高 14.30s** | **最高 1938.9 MiB** |

注：`Fm2555BridgeFramesWitnesses` 另含 2 个 `DivFrame` 见证定义（`P33.frame_t`、`P49.frame_t`），`Fm2555JoinedFrameWitnesses` 另含 2 个 `DivFrame` 见证定义（`frame_t`、`frame_f`），已一并纳入逐条公理检查。

## 候选定义的放置方案与依据

按照票 #2570 做法条款及证明道不可导入测试道的门禁规则：

1. **一般性定理陈述直接依赖的候选定义**，放入 `Chan.Proofs.DirectionReadersDefs`（以及 `Chan.Proofs.DirectionReadersStructure` 中：`IsDualDecomp` 是结构体，`ReaderMirrorEquiv`、`readerVector`、`agreementRow` 是定义，`RowMin` 是缩写），不进 `Chan/Defs/`：
   - `DirReader`、`readOpen`、`readClose`、`readPrice`、`readOpenClose`、`readOpenPrice`、`readClosePrice`、`readAllThree`
   - `firstPointWith`、`firstPointNoConnDir`、`firstPoint_noConnDir`、`net`、`c9`（主干现行：`Chan.Defs.Signal.firstPoint`；相等与关系见 `firstPointWith_main_eq`、`c9_implies_c8`、`c9_eq_c8`）
   - `oscillationPointWith`、`oscillationPoint_open`、`oscillationPoint_close`、`confirmedOscBuyWith`、`confirmedOscSellWith`（主干现行：`Chan.Defs.Signal.oscillationPoint`、`Chan.Defs.Signal.isConfirmedOscillationBuy`、`Chan.Defs.Signal.isConfirmedOscillationSell`；相等见 `oscillationPointWith_main_eq`、`confirmedOscBuyWith_main_eq`、`confirmedOscSellWith_main_eq`）
   - `LivenessHypWith`（主干现行：`Chan.Hypotheses.LivenessHyp`；等价见 `livenessHypWith_main_iff`）
2. **仅供见证使用的候选定义与简写**，放入 `ChanTest.Fm2555StructureWitnesses`，不进 `Chan/Defs/` 也不进 `Chan/Proofs/`：
   - `readPriceBiasUp`（平端偏多反例专用）
   - `firstPointConn`、`firstPoint_open`、`firstPoint_close`、`firstPoint_price`、`firstPoint_openClose`、`firstPoint_openPrice`、`firstPoint_closePrice`、`firstPoint_allThree`
   - `oscillationPoint_price`、`oscillationPoint_openClose`、`oscillationPoint_openPrice`、`oscillationPoint_closePrice`、`oscillationPoint_allThree`
   - `LivenessHyp_open`、`LivenessHyp_close`、`LivenessHyp_price`、`LivenessHyp_allThree`
3. 候选注明未落地，主干对应与相等定理集中列在模块头，并非每一条都有独立指针（第一轮返修同时在 `DirectionReadersDefs` 的 C3 至 C7 独立候选文档串追加了指向模块头五条主干组合定理的说明）。名称检查读数如下：第一轮头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 上 125 项全限定名通过，作者简称驱动 120 项中 116 项通过，`exit`、`completed`、`u.dir` 需补类型或作用域，`dir_flip_inj` 在并开的命名空间中有歧义；返修后四处已分别改为 `Seg.exit`、`StageLedger.completed`、`Seg.dir`、`Chan.Proofs.DirectionReadersStructure.dir_flip_inj`，作者在提交前的返修工作区完成 126 项全名与 126 项简称检查，均通过（本机日志不记录运行头，12 个返修文件随后以相同内容提交并合并）；第二轮独审在头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46` 上另行实跑这两组检查，均退出 0。

## 逐条去向表

### 一、研究稿五份（`c69c700f105b4ad04398fdc94cb7c31ca4ee0484`，`Research2555/`）

| 来源文件与行号 | 可见性 | 来源名 | 去向路径与行号 | 去向名或处置理由 |
|---|---|---|---|---|
| `Defs.lean:108` | 公开 | `Research2555.firstPointWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:166` | `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq` |
| `Defs.lean:167` | 公开 | `Research2555.oscillationPointWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:211` | `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq` |
| `Defs.lean:207` | 公开 | `Research2555.confirmedOscBuyWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:252` | `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq` |
| `Defs.lean:217` | 公开 | `Research2555.confirmedOscSellWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:265` | `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq` |
| `Defs.lean:248` | 公开 | `Research2555.livenessHypWith_main_iff` | `Chan/Proofs/DirectionReadersDefs.lean:300` | `Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff` |
| `Structure.lean:44` | 公开 | `Research2555.Structure.dir_flip_flip` | `Chan/Proofs/DirectionReadersStructure.lean:91` | `Chan.Proofs.DirectionReadersStructure.dir_flip_flip` |
| `Structure.lean:46` | 公开 | `Research2555.Structure.dir_flip_inj` | `Chan/Proofs/DirectionReadersStructure.lean:96` | `Chan.Proofs.DirectionReadersStructure.dir_flip_inj`（证明体直接引用 `Chan.Proofs.InterfaceLaws.dir_flip_inj`） |
| `Structure.lean:49` | 公开 | `Research2555.Structure.readOpen_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:100` | `Chan.Proofs.DirectionReadersStructure.readOpen_mirror` |
| `Structure.lean:57` | 公开 | `Research2555.Structure.readClose_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:109` | `Chan.Proofs.DirectionReadersStructure.readClose_mirror` |
| `Structure.lean:61` | 公开 | `Research2555.Structure.readPrice_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:114` | `Chan.Proofs.DirectionReadersStructure.readPrice_mirror` |
| `Structure.lean:71` | 私有 | `Research2555.Structure.option_map_eq_some_iff_flip` | `Chan/Proofs/DirectionReadersStructure.lean:124` | `Chan.Proofs.DirectionReadersStructure.option_map_eq_some_iff_flip` |
| `Structure.lean:79` | 公开 | `Research2555.Structure.readOpenClose_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:133` | `Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror` |
| `Structure.lean:91` | 公开 | `Research2555.Structure.readOpenPrice_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:146` | `Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror` |
| `Structure.lean:103` | 公开 | `Research2555.Structure.readClosePrice_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:159` | `Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror` |
| `Structure.lean:115` | 公开 | `Research2555.Structure.readAllThree_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:172` | `Chan.Proofs.DirectionReadersStructure.readAllThree_mirror` |
| `Structure.lean:130` | 私有 | `Research2555.Structure.bar_eq` | 未单列（由主干替代） | 改由 `Chan.Proofs.InterfaceLaws.dual_core` 与 `zZone_dual` 替代，不再需要 |
| `Structure.lean:134` | 私有 | `Research2555.Structure.ahead_dual` | `Chan/Proofs/DirectionReadersStructure.lean:187` | `Chan.Proofs.DirectionReadersStructure.ahead_dual` |
| `Structure.lean:138` | 私有 | `Research2555.Structure.edge_dual` | `Chan/Proofs/DirectionReadersStructure.lean:191` | `Chan.Proofs.DirectionReadersStructure.edge_dual` |
| `Structure.lean:142` | 私有 | `Research2555.Structure.dualCenter_core` | 未单列（复用主干） | 直接复用 `Chan.Proofs.InterfaceLaws.dual_core` |
| `Structure.lean:148` | 私有 | `Research2555.Structure.dualCenter_stop` | 未单列（复用主干） | 直接复用 `Chan.Proofs.InterfaceLaws.dual_stop` |
| `Structure.lean:151` | 私有 | `Research2555.Structure.dualCenter_extendsWith` | `Chan/Proofs/DirectionReadersStructure.lean:195` | `Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`（证明体复用 `dual_core` 与 `dualBar_overlaps`） |
| `Structure.lean:157` | 私有 | `Research2555.Structure.decide_eq_of_iff` | `Chan/Proofs/DirectionReadersStructure.lean:201` | `Chan.Proofs.DirectionReadersStructure.decide_eq_of_iff` |
| `Structure.lean:163` | 私有 | `Research2555.Structure.dualDecomp_prices?` | `Chan/Proofs/DirectionReadersStructure.lean:207` | `Chan.Proofs.DirectionReadersStructure.dualDecomp_prices?` |
| `Structure.lean:180` | 私有 | `Research2555.Structure.dualDecomp_recent` | `Chan/Proofs/DirectionReadersStructure.lean:224` | `Chan.Proofs.DirectionReadersStructure.dualDecomp_recent` |
| `Structure.lean:190` | 私有 | `Research2555.Structure.dualDecomp_phaseAt` | `Chan/Proofs/DirectionReadersStructure.lean:234` | `Chan.Proofs.DirectionReadersStructure.dualDecomp_phaseAt` |
| `Structure.lean:216` | 公开 | `Research2555.Structure.oscillationPointWith_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:262` | `Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror` |
| `Structure.lean:250` | 私有 | `Research2555.Structure.dualCenter_zSegs` | 未单列（复用主干） | 主干 `Chan.Proofs.InterfaceLaws.zSegs_dual` 已覆盖并经 `zZone_dual` 复用 |
| `Structure.lean:272` | 私有 | `Research2555.Structure.coreHull_eq` | 未单列（复用主干） | 由 `Chan.Proofs.InterfaceLaws.zZone_dual` 替代，不再需要 |
| `Structure.lean:276` | 私有 | `Research2555.Structure.hullStep_dual` | 未单列（复用主干） | 由 `Chan.Proofs.InterfaceLaws.zZone_dual` 替代，不再需要 |
| `Structure.lean:283` | 私有 | `Research2555.Structure.foldl_dualBar` | 未单列（复用主干） | 由 `Chan.Proofs.InterfaceLaws.zZone_dual` 替代，不再需要 |
| `Structure.lean:291` | 私有 | `Research2555.Structure.dualCenter_zZone_hull` | `Chan/Proofs/DirectionReadersStructure.lean:296` | `Chan.Proofs.DirectionReadersStructure.dualCenter_zZone_hull`（证明体直接引用 `zZone_dual`） |
| `Structure.lean:302` | 私有 | `Research2555.Structure.gapUp_dualBar` | `Chan/Proofs/DirectionReadersStructure.lean:301` | `Chan.Proofs.DirectionReadersStructure.gapUp_dualBar` |
| `Structure.lean:306` | 私有 | `Research2555.Structure.gapDown_dualBar` | `Chan/Proofs/DirectionReadersStructure.lean:305` | `Chan.Proofs.DirectionReadersStructure.gapDown_dualBar` |
| `Structure.lean:310` | 私有 | `Research2555.Structure.classifyTrend_dual` | `Chan/Proofs/DirectionReadersStructure.lean:309` | `Chan.Proofs.DirectionReadersStructure.classifyTrend_dual` |
| `Structure.lean:364` | 私有 | `Research2555.Structure.any_eq_of_map_eq` | `Chan/Proofs/DirectionReadersStructure.lean:363` | `Chan.Proofs.DirectionReadersStructure.any_eq_of_map_eq` |
| `Structure.lean:382` | 公开 | `Research2555.Structure.firstPointWith_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:383` | `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` |
| `Structure.lean:451` | 公开 | `Research2555.Structure.firstPointNoConnDir_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:454` | `Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror` |
| `Structure.lean:517` | 公开 | `Research2555.Structure.readPriceBiasUp_not_mirror` | `ChanTest/Fm2555StructureWitnesses.lean:319` | `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirror` |
| `Structure.lean:531` | 公开 | `Research2555.Structure.depth0_close_eq_open` | `Chan/Proofs/DirectionReadersStructure.lean:623` | `Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open` |
| `Structure.lean:536` | 公开 | `Research2555.Structure.depth0_openClose_eq_open` | `Chan/Proofs/DirectionReadersStructure.lean:629` | `Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open` |
| `Structure.lean:545` | 公开 | `Research2555.Structure.seg_priceDir?_eq_open_iff` | `Chan/Proofs/DirectionReadersStructure.lean:639` | `Chan.Proofs.DirectionReadersStructure.seg_priceDir?_eq_open_iff` |
| `Structure.lean:575` | 公开 | `Research2555.Structure.segment_toSeg_priceDir?` | `Chan/Proofs/DirectionReadersStructure.lean:670` | `Chan.Proofs.DirectionReadersStructure.segment_toSeg_priceDir?` |
| `Structure.lean:591` | 公开 | `Research2555.Structure.depth0_all_seven_agree_of_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:687` | `Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned` |
| `Structure.lean:639` | 公开 | `Research2555.Structure.depth0_flat_price_ne_open` | `ChanTest/Fm2555StructureWitnesses.lean:390` | `ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open` |
| `Structure.lean:656` | 私有 | `Research2555.Structure.altSeq_dir_period` | `Chan/Proofs/DirectionReadersStructure.lean:763` | `Chan.Proofs.DirectionReadersStructure.altSeq_dir_period` |
| `Structure.lean:686` | 私有 | `Research2555.Structure.mapM_coarsen_len_get` | `Chan/Proofs/DirectionReadersStructure.lean:793` | `Chan.Proofs.DirectionReadersStructure.mapM_coarsen_len_get` |
| `Structure.lean:709` | 私有 | `Research2555.Structure.stage_ascend_dir_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:816` | `Chan.Proofs.DirectionReadersStructure.stage_ascend_dir_aligned` |
| `Structure.lean:762` | 私有 | `Research2555.Structure.realize_len_eq` | `Chan/Proofs/DirectionReadersStructure.lean:869` | `Chan.Proofs.DirectionReadersStructure.realize_len_eq` |
| `Structure.lean:782` | 私有 | `Research2555.Structure.ascend_raw_eq` | `Chan/Proofs/DirectionReadersStructure.lean:889` | `Chan.Proofs.DirectionReadersStructure.ascend_raw_eq` |
| `Structure.lean:795` | 私有 | `Research2555.Structure.realize_dir_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:902` | `Chan.Proofs.DirectionReadersStructure.realize_dir_aligned` |
| `Structure.lean:864` | 公开 | `Research2555.Structure.tower_open_close_iff_odd` | `Chan/Proofs/DirectionReadersStructure.lean:974` | `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` |
| `Structure.lean:970` | 公开 | `Research2555.Structure.tower_seam_alternates` | `Chan/Proofs/DirectionReadersStructure.lean:1086` | `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` |
| `Structure.lean:991` | 公开 | `Research2555.Structure.tower_all_seven_agree_on_odd_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:1111` | `Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned` |
| `Structure.lean:1035` | 公开 | `Research2555.Structure.odd3_zigzag_flat_price_ne_open` | `ChanTest/Fm2555StructureWitnesses.lean:413` | `ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open` |
| `Structure.lean:1054` | 公开 | `Research2555.Structure.odd5_zigzag_lead_price_opp_open` | `ChanTest/Fm2555StructureWitnesses.lean:431` | `ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open` |
| `Structure.lean:1071` | 公开 | `Research2555.Structure.shortest4_all_three_distinct` | `ChanTest/Fm2555StructureWitnesses.lean:449` | `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct` |
| `Structure.lean:1084` | 公开 | `Research2555.Structure.shortest4_open_eq_price_ne_close` | `ChanTest/Fm2555StructureWitnesses.lean:465` | `ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close` |
| `Structure.lean:1092` | 公开 | `Research2555.Structure.min_base_len_open_ne_close_block` | `Chan/Proofs/DirectionReadersStructure.lean:1159` | `Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block` |
| `Structure.lean:1107` | 公开 | `Research2555.Structure.min_base_len_oscillation_open_ne_close` | `Chan/Proofs/DirectionReadersStructure.lean:1220` | `Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close` |
| `Reachability.lean:44` | 私有 | `Research2555.Reachability.firstPointWith_eq_false_of_no_completed` | `Chan/Proofs/DirectionReadersReachability.lean:60` | `Chan.Proofs.DirectionReadersReachability.firstPointWith_eq_false_of_no_completed` |
| `Reachability.lean:53` | 私有 | `Research2555.Reachability.firstPointWith_eq_false_of_rank_none` | `Chan/Proofs/DirectionReadersReachability.lean:69` | `Chan.Proofs.DirectionReadersReachability.firstPointWith_eq_false_of_rank_none` |
| `Reachability.lean:77` | 公开 | `Research2555.Reachability.sameLevel0_firstPoint_false` | `Chan/Proofs/DirectionReadersReachability.lean:96` | `Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false` |
| `Reachability.lean:87` | 公开 | `Research2555.Reachability.sameLevelSearchLead0_firstPoint_false` | `Chan/Proofs/DirectionReadersReachability.lean:109` | `Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false` |
| `Reachability.lean:98` | 公开 | `Research2555.Reachability.sameLevelSearchLead1_firstPoint_false` | `Chan/Proofs/DirectionReadersReachability.lean:122` | `Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false` |
| `Reachability.lean:209` | 公开 | `Research2555.Reachability.sameLevel0_open_eq_close` | `Chan/Proofs/DirectionReadersReachability.lean:232` | `Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close` |
| `Reachability.lean:328` | 私有 | `Research2555.Reachability.win_start_stop` | `Chan/Proofs/DirectionReadersReachability.lean:348` | `Chan.Proofs.DirectionReadersReachability.win_start_stop` |
| `Reachability.lean:363` | 私有 | `Research2555.Reachability.zZone_contains_zSeg` | `Chan/Proofs/DirectionReadersReachability.lean:381` | `Chan.Proofs.DirectionReadersReachability.zZone_contains_zSeg` |
| `Reachability.lean:399` | 私有 | `Research2555.Reachability.zZone_contains_a` | `Chan/Proofs/DirectionReadersReachability.lean:417` | `Chan.Proofs.DirectionReadersReachability.zZone_contains_a` |
| `Reachability.lean:403` | 私有 | `Research2555.Reachability.firstBreakOrExpand?_stop_le` | `Chan/Proofs/DirectionReadersReachability.lean:421` | `Chan.Proofs.DirectionReadersReachability.firstBreakOrExpand?_stop_le` |
| `Reachability.lean:507` | 公开 | `Research2555.Reachability.noCap_firstPoint_false` | `Chan/Proofs/DirectionReadersReachability.lean:527` | `Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false` |
| `Reachability.lean:747` | 公开 | `Research2555.Reachability.searchLead_zigzag_len4_price_eq_close` | `Chan/Proofs/DirectionReadersReachability.lean:757` | `Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close` |
| `Reachability.lean:928` | 公开 | `Research2555.Reachability.sameLevel0_osc_flat_9segs` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:65` | `ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs` |
| `Reachability.lean:948` | 公开 | `Research2555.Reachability.noCap_osc_13segs` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:88` | `ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs` |
| `Reachability.lean:1080` | 公开 | `Research2555.Reachability.sameLevelSearchLead0_osc_10segs` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:167` | `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs` |
| `Reachability.lean:1089` | 公开 | `Research2555.Reachability.carryNine_all8_and_cleanSplit_osc_reachable` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:178` | `ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable` |
| `Reachability.lean:1209` | 公开 | `Research2555.Reachability.carryNine_default_and_cleanSplit_firstPoint_33segs` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:134` | `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs` |
| `Reachability.lean:1317` | 公开 | `Research2555.Reachability.carryNine_requireEntry_all4_firstPoint_41segs` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:243` | `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs` |
| `Consistency.lean:26` | 公开 | `Research2555.Consistency.firstPoint_oscillation_disjoint` | `Chan/Proofs/DirectionReadersCoupling.lean:52` | `Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint` |
| `Consistency.lean:38` | 公开 | `Research2555.Consistency.oscillation_buy_sell_disjoint` | `Chan/Proofs/DirectionReadersCoupling.lean:65` | `Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint` |
| `Consistency.lean:59` | 公开 | `Research2555.Consistency.firstPoint_buy_sell_disjoint` | `Chan/Proofs/DirectionReadersCoupling.lean:87` | `Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint` |
| `Consistency.lean:103` | 公开 | `Research2555.Consistency.tower_even_next_open_eq` | `Chan/Proofs/DirectionReadersCoupling.lean:130` | `Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` |
| `Consistency.lean:125` | 公开 | `Research2555.Consistency.oscillation_open_blocks_confirmation_on_even` | `Chan/Proofs/DirectionReadersCoupling.lean:154` | `Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even` |
| `Consistency.lean:159` | 公开 | `Research2555.Consistency.oscillation_close_guarantees_confirmation` | `Chan/Proofs/DirectionReadersCoupling.lean:189` | `Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation` |
| `Consistency.lean:195` | 公开 | `Research2555.Consistency.firstPoint_leave_open_blocks_rebound_on_even` | `Chan/Proofs/DirectionReadersCoupling.lean:225` | `Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even` |
| `Consistency.lean:234` | 公开 | `Research2555.Consistency.firstPoint_leave_close_guarantees_rebound` | `Chan/Proofs/DirectionReadersCoupling.lean:265` | `Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound` |
| `Consistency.lean:299` | 私有 | `Research2555.Consistency.win_ss_local` | 未单列（去重内联） | 与 `Reachability.lean:328` 的 `win_start_stop` 同题，夹具中已内联至 `Fm2555StructureWitnesses.mkOscDecomp` |
| `Consistency.lean:389` | 公开 | `Research2555.Consistency.osc_open_blocks_confirmed_witness` | `ChanTest/Fm2555CouplingWitnesses.lean:81` | `ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness` |
| `Consistency.lean:491` | 公开 | `Research2555.Consistency.conn_open_price_vs_close_witness` | `ChanTest/Fm2555CouplingWitnesses.lean:205` | `ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness` |
| `Consistency.lean:596` | 公开 | `Research2555.Consistency.leave_open_vs_divJudge_polarity_witness` | `ChanTest/Fm2555CouplingWitnesses.lean:316` | `ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness` |
| `Cases.lean:59` | 公开 | `Research2555.Cases.case054_d0_all_agree` | `ChanTest/Fm2555CasesWitnesses.lean:76` | `ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree`（回归） |
| `Cases.lean:105` | 公开 | `Research2555.Cases.case054_d1_all_agree` | `ChanTest/Fm2555CasesWitnesses.lean:124` | `ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree`（回归） |
| `Cases.lean:172` | 公开 | `Research2555.Cases.case033_d1_all_agree` | `ChanTest/Fm2555CasesWitnesses.lean:192` | `ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree`（回归） |

### 二、独审补证十四份（`30a8f191f565d5b55afc3a899ac11fb5007ebbc1`，`pre-research/fm-pre-2555-audit/`）

| 来源文件与行号 | 可见性 | 来源名 | 去向路径与行号 | 去向名或处置理由 |
|---|---|---|---|---|
| `Agreement.lean:17` | 公开 | `Audit2555.Agreement.exactRow` | `Chan/Proofs/DirectionReadersStructure.lean:742` | `Chan.Proofs.DirectionReadersStructure.agreement_exactRow` |
| `AllAxioms.lean:1-80` | 脚本 | 七条 `import`、66 次公理打印及空行组成的仓外检查脚本 | 不入库 | 入库文件禁留裸 `#print axioms`；已由仓外 `check_axioms.lean` 对全部 89 条新增公开定理与 4 个 `DivFrame` 见证复核 |
| `Bounds.lean:9` | 公开 | `Audit2555.Bounds.three` | `Chan/Proofs/DirectionReadersStructure.lean:1147` | `Chan.Proofs.DirectionReadersStructure.min_base_len_block_three` |
| `Bounds.lean:15` | 公开 | `Audit2555.Bounds.oscBounds` | `Chan/Proofs/DirectionReadersStructure.lean:1176` | `Chan.Proofs.DirectionReadersStructure.oscillationPointWith_cut_bounds` |
| `Bounds.lean:32` | 公开 | `Audit2555.Bounds.nine` | `Chan/Proofs/DirectionReadersStructure.lean:1201` | `Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine` |
| `BridgeFrames.lean:17` | 公开 | `Audit2555.BridgeFrames.P33.history` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:58` | `ChanTest.Fm2555BridgeFramesWitnesses.P33.history` |
| `BridgeFrames.lean:82` | 公开 `def` | `Audit2555.BridgeFrames.P33.frame_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:129` | `ChanTest.Fm2555BridgeFramesWitnesses.P33.frame_t` |
| `BridgeFrames.lean:90` | 公开 | `Audit2555.BridgeFrames.P33.verified_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:141` | `ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t` |
| `BridgeFrames.lean:106` | 公开 | `Audit2555.BridgeFrames.P49.history` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:161` | `ChanTest.Fm2555BridgeFramesWitnesses.P49.history` |
| `BridgeFrames.lean:171` | 公开 `def` | `Audit2555.BridgeFrames.P49.frame_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:232` | `ChanTest.Fm2555BridgeFramesWitnesses.P49.frame_t` |
| `BridgeFrames.lean:179` | 公开 | `Audit2555.BridgeFrames.P49.verified_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:244` | `ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t` |
| `Delegate.lean:8` | 私有 | `Audit2555.Delegate.win_start_stop` | 未单列（去重内联） | 与 `Reachability.lean:328` 同题，夹具中已内联至 `Fm2555StructureWitnesses.mkOscDecompCompleted` |
| `Delegate.lean:97` | 公开 | `Audit2555.Delegate.concrete` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:219` | `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs` |
| `Domain.lean:6` | 公开 | `Audit2555.Domain.c9ImpliesC8` | `Chan/Proofs/DirectionReadersDefs.lean:360` | `Chan.Proofs.DirectionReadersDefs.c9_implies_c8` |
| `Domain.lean:16` | 公开 | `Audit2555.Domain.c9EqC8` | `Chan/Proofs/DirectionReadersDefs.lean:374` | `Chan.Proofs.DirectionReadersDefs.c9_eq_c8` |
| `Extra.lean:11` | 公开 | `Audit2555.Extra.negativeCases` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:99` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases` |
| `Extra.lean:15` | 公开 | `Audit2555.Extra.sellAbsent` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:107` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_sellAbsent` |
| `Extra.lean:27` | 公开 | `Audit2555.Extra.table` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:130` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_combinationTable` |
| `Extra.lean:31` | 公开 | `Audit2555.Extra.f2Deep` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:141` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep` |
| `Extra.lean:39` | 公开 | `Audit2555.Extra.independentHistory` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:149` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory` |
| `Joined.lean:11` | 公开 | `Audit2555.Joined.history` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:335` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history` |
| `Joined.lean:73` | 公开 | `Audit2555.Joined.witness_t` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:360` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs` |
| `Joined.lean:81` | 公开 | `Audit2555.Joined.witness_f` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:369` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs` |
| `JoinedFrame.lean:13` | 公开 | `Audit2555.JoinedFrame.history` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:56` | `ChanTest.Fm2555JoinedFrameWitnesses.history` |
| `JoinedFrame.lean:79` | 公开 `def` | `Audit2555.JoinedFrame.frame_t` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:130` | `ChanTest.Fm2555JoinedFrameWitnesses.frame_t` |
| `JoinedFrame.lean:87` | 公开 | `Audit2555.JoinedFrame.verified_t` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:142` | `ChanTest.Fm2555JoinedFrameWitnesses.verified_t` |
| `JoinedFrame.lean:96` | 公开 `def` | `Audit2555.JoinedFrame.frame_f` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:152` | `ChanTest.Fm2555JoinedFrameWitnesses.frame_f` |
| `JoinedFrame.lean:104` | 公开 | `Audit2555.JoinedFrame.verified_f` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:164` | `ChanTest.Fm2555JoinedFrameWitnesses.verified_f` |
| `Mirror9.lean:10-215` | 私有（20 条） | `option_map_eq_some_iff_flip`、`bar_eq`、`ahead_dual`、`edge_dual`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_extendsWith`、`decide_eq_of_iff`、`dualDecomp_prices?`、`dualDecomp_recent`、`dualDecomp_phaseAt`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`、`dualCenter_zZone_hull`、`gapUp_dualBar`、`gapDown_dualBar`、`classifyTrend_dual`、`any_eq_of_map_eq` | 未单列（去重复用） | 全部为 `Structure.lean` 同名私有引理副本；将 `c9_mirror` 置入 `DirectionReadersStructure` 后共享同一套私有引理及主干 `InterfaceLaws` 声明，零重复 |
| `Mirror9.lean:234` | 公开 | `Audit2555.Mirror9.c9Mirror` | `Chan/Proofs/DirectionReadersStructure.lean:547` | `Chan.Proofs.DirectionReadersStructure.c9_mirror` |
| `More.lean:24` | 公开 | `Audit2555.More.biasNotMirror` | `ChanTest/Fm2555StructureWitnesses.lean:347` | `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv` |
| `More.lean:34` | 公开 | `Audit2555.More.netMirror` | `Chan/Proofs/DirectionReadersStructure.lean:526` | `Chan.Proofs.DirectionReadersStructure.net_mirror` |
| `Next.lean:8` | 私有 | `Audit2555.Next.win_ss_local` | 未单列（去重内联） | 与 `Reachability.lean:328` 同题，夹具中已内联至 `Fm2555StructureWitnesses.mkOscDecomp` |
| `Next.lean:72` | 公开 | `Audit2555.Next.restore` | `ChanTest/Fm2555CouplingWitnesses.lean:114` | `ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs` |
| `Probe.lean:46` | 公开 | `Audit2555.grids` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:63` | `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids`（原文件裸 `#eval` 不入库） |
| `Probe.lean:47` | 公开 | `Audit2555.twoWindows` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:80` | `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows` |
| `Seeded.lean:70` | 公开 | `Audit2555.Seeded.witness_t` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:297` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs` |
| `Seeded.lean:78` | 公开 | `Audit2555.Seeded.witness_f` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:308` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs` |

### 三、独审目录中的两份 #2320 基线可达性文件（`inventory/baseline/`）

| 来源文件与行号 | 可见性 | 来源名 | 去向或处置理由 |
|---|---|---|---|
| `BaselineReachability.lean:10` | 公开 | `Audit2320.fromTowerClosing` | 不重入库：已由 PR #2563 入库为 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq`（推广至任意 `LinearOrder P`） |
| `BaselineReachability.lean:30` | `example` | `Audit2320.<anon@30>` | 不重入库：已由 PR #2563 入库为 `ChanTest.Closeout2320Witnesses.oscillationTower_canonical_valid` |
| `BaselineReachability.lean:56` | 公开 | `Audit2320.reachableOscillation` | 不重入库：已由 PR #2563 入库为 `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable` |
| `BaselineReachability.lean:61` | 公开 | `Audit2320.ordinaryUnconfirmed` | 不重入库：已由 PR #2563 入库为 `Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed`（推广至任意 `LinearOrder P`） |
| `BaselineReachability.lean:67` | 公开 | `Audit2320.beforeCapUnconfirmed` | 不重入库：已由 PR #2563 入库为 `Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed`（推广至任意 `LinearOrder P`） |
| `BaselineReachableTrend.lean:10` | 公开 | `Audit2320Trend.fromTowerClosing` | 不重入库：已由 PR #2563 去重入库为 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` |
| `BaselineReachableTrend.lean:66` | 公开 | `Audit2320Trend.flipReachable` | 不重入库：已由 PR #2563 入库为 `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable` |
| `BaselineReachableTrend.lean:71` | 公开 | `Audit2320Trend.canon` | 不重入库：已由 PR #2563 入库为 `ChanTest.Closeout2320Witnesses.trendTower_canonical_valid` |

## 与主干已有声明的重叠对照（含私有辅助引理与夹具）

以下行号对应第二轮核验头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`。

| 新增侧声明 | 主干已有声明 | 关系与处理 |
|---|---|---|
| `Chan.Proofs.DirectionReadersStructure.dir_flip_inj` | `Chan.Proofs.InterfaceLaws.dir_flip_inj` | 同题（主干为双向 `↔`，新增侧保留研究稿单向签名 `{x y : Dir} (h : x.flip = y.flip) : x = y`）；取主干等价式的 `.mp`，由翻转后相等推出原方向相等，不重证 |
| `Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`（私有）与 `dualCenter_zZone_hull`（私有） | `Chan.Proofs.InterfaceLaws.dual_core`、`dual_stop`、`dualBar_overlaps`、`zSegs_dual`、`zZone_dual` | `extendsWith` 由 `dual_core`、`dualBar_overlaps` 推出，`zZone_hull` 由 `zZone_dual` 取投影；其余旧辅助（`bar_eq`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`）有的被间接覆盖，有的不再需要，已删去并复用主干 |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` | `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` | 不同题但局部复用：`tower_open_close_iff_odd` 证明体显式调用 `ofTowerStage_closingDir_eq` 将 `d.closingDir?` 改写为 `t.closingDir? (n + 1)` |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、`tower_seam_alternates`、私有 `altSeq_dir_period` 与公开 `dir_flip_flip` | `ChanTest.Fm10bParity.O1`、`O2` 及私有 `dir_period`、`flip_flip` | 不同题：`O1` 刻画单个 `CutRow` 非末块奇偶与上层起笔交替的等价，`O2` 为底层奇长切片首末同向单向蕴含；本组定理将底层两端绑定到经塔提取的正深度 `Decomposition` 与 `closingDir?` 并覆盖末块及跨块收起接缝。`altSeq_dir_period` 为私有，`dir_flip_flip` 为公开，与测试道私有 `dir_period`、`flip_flip` 同题异名（证明道不导入测试道，保留） |
| `Chan.Proofs.DirectionReadersStructure.mapM_coarsen_len_get`（私有，`:793`，原 r1 `:791`）及 `stage_ascend_dir_aligned`（`:821,:853`，原 r1 `:819,:851`） | `Chan.Proofs.RealEndpoints` 私有粗化引理（`:247`）及层对齐与首端点定理 | 私有粗化引理同题；`stage_ascend_dir_aligned` 直接复用 `RealEndpoints` 的层对齐与首端点定理 |
| `Chan.Proofs.DirectionReadersReachability.win_start_stop`（私有，现行及首轮均从第 348 行开始） | `Chan.Proofs.Fm10bExpandBranch` 私有窗口结果（`:471`）及 `Chan.Proofs.CanonicalTower.win_fields` | 与 `Fm10bExpandBranch:471` 的私有窗口结果重叠，其中覆盖与上界两项也见 `Chan.Proofs.CanonicalTower.win_fields` |
| `ChanTest.Fm2555StructureWitnesses.mkSegInt`（`:140`）、`segsOfPathInt`（`:148`） | `ChanTest.Closeout2320Witnesses.mkStepSeg` 及主干造路径夹具 | `mkSegInt` 与 `Closeout2320Witnesses.mkStepSeg` 定义相同，`segsOfPathInt` 与主干造路径夹具同构 |
| `Chan.Proofs.DirectionReadersDefs.oscillationPointWith`、`firstPointWith` | `ChanTest.Closeout2320Witnesses.oscillationWithDir`、`firstPointWithConnectorDir` | 主干测试道的 `oscillationWithDir` 与 `firstPointWithConnectorDir` 分别是新接口固定整数价格、读取器，后者再固定离开收笔的特例 |
| `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs` | `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`、`oscillationTower_canonical_valid` | 同源 10 段路径与规则、陈述不同：主干以局部 `oscillationWithDir` 陈述，新增条对接 #2555 参数化读取器接口并显式断言 `length = 10`（配对 10 段下界）；`probe_osc_grids` 与 `extra_sellAbsent` 共用本例分解 `dSLSearch0`，分别独立计算矩阵及卖侧结果，不调用本定理；保留并在文档串注明重叠 |
| `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs` | `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable` | 有交集不同题：主干 86 段覆盖 `carryNineRule` 组 5，本见证以 41 段同时覆盖 `requireEntry` 全部四组（组 3 至 6） |
| `ChanTest.Fm2555TrendReachabilityWitnesses` 与 `Fm2555BridgeFramesWitnesses` 的一买翻转见证 | `ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry` | 不同题：主干为手构深度 1 分解（未调用 `ofTowerStage?`）修改单段起笔方向，新增各条均为真实规范塔经 `ofTowerStage?` 提取（含同一历史绑定 `DivFrame` 接主干真实 `divJudge`） |
| `Chan.Proofs.DirectionReadersDefs.firstPointWith` | `Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith` | 同名异义且分属不同命名空间：前者参数化离开段与连接段方向读取器（#2555），后者参数化小转大接线（#2556） |

## 全部适配改动清单

全部 89 条新增公开定理与见证以及 4 个 `DivFrame` 见证定义的陈述与研究稿或独审原件逐条一致，未弱化结论、未加强前提、未替换被证对象；以下工程适配不改变公开命题。按逐条去向表保留 25 条私有引理（`DirectionReadersStructure` 19 条、`DirectionReadersReachability` 6 条）。

1. **模块头、命名空间与资源选项适配**：全部 12 个文件按主干模块制改写为 `module`、精确 `public import`、`@[expose] public section`；移除研究稿与独审原件中全部裸 `#print axioms` 与 `#eval`，`Probe.ends` 等诊断辅助随求值指令移出。参数可由节变量引入或改为显式；证明道不沿用原稿文件级资源选项，部分测试道保留本地预算。
2. **复用主干证明体与删除重复私有引理**：
   - `DirectionReadersStructure.dir_flip_inj` 取 `(Chan.Proofs.InterfaceLaws.dir_flip_inj x y).mp h`。
   - `DirectionReadersStructure` 的镜像引理与定理改为复用 `Chan.Proofs.InterfaceLaws` 的 `dual_core`、`dual_stop`、`dualBar_overlaps`、`zZone_dual`，删除原稿 7 条重复私有引理（`bar_eq`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`）及私有辅助定义 `dualCoreHull`、`hullStep`；`Mirror9.lean` 复写的 20 条私有引理与 `Structure.lean` 合并去重。
   - `DirectionReadersStructure.tower_open_close_iff_odd` 证明体调用 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` 改写 `readClose`。
3. **测试夹具与辅助定义的改名、归并与可见性适配**（逐名见第一轮核验记录 `辅助定义对账.md`）：
   - 多态恒真力度 `Fm2555StructureWitnesses.trueJudge` 对应独审 `Probe.lean:30` 的 `tj`，并合并研究稿各处整数版本。
   - 趋势夹具 `Fm2555TrendReachabilityWitnesses.mkFPDecomp9` 从固定 33 段基底推广为传入基底，并归并 37 段与 79 段夹具。
   - 整数与有理数造段和造路径（`mkSegInt`、`segsOfPathInt`、`mkSegRat`、`segsOfPathRat`）、镜像小分解（`smallDecomp`）、一致域向量（`readerVector`、`agreementRow`）、矩阵简写及各测试族夹具均有改名或归并。
   - 合并去重 `Consistency.lean`、`Delegate.lean`、`Next.lean` 中重复的私有引理 `win_ss_local`、`win_start_stop` 与夹具 `mkOsc4Decomp`、`mkOscDecompCompleted`，统一收敛至 `Fm2555StructureWitnesses.mkOscDecomp` 与 `mkOscDecompCompleted`（窗口起止性质内联为局部 `have hw` 以满足 `@[expose] public def` 不可引用 `private` 声明的 Lean 4.36 模块制要求）。
   - 因 `@[expose] public def` 不可引用 `private def`，将仅供见证构造使用的夹具定义放开为所在 `ChanTest` 模块内的公开定义并标注测试夹具：`Fm2555StructureWitnesses.mkOscDecomp`、`mkOscDecompCompleted`；`Fm2555TrendReachabilityWitnesses.mkFPDecomp9`、`mkFPDecompReq`；`Fm2555CouplingWitnesses.mkFP10Int`、`pricePot`、`dispRecipe`、`mkFP10Q`；`Fm2555BridgeFramesWitnesses.pot`、`P33.mkFPDecomp`、`P49.mkFPDecomp`；`Fm2555JoinedFrameWitnesses.pot`、`mkFPDecomp`。上述 `mkFP` 与 `mkOsc` 一族构造器仅构造分解，本身不普遍保证 `ValidDecomp` 或 `IsCanonical`，具体输入均在对应见证定理中另行核验。
4. **宇宙与未用绑定微调（不改陈述）**：
   - `DirectionReadersDefs` 中 `ParameterizedSignals` 节由隐式 `Type _` 统一为显式 `universe u` 的 `Type u`，与原签名等价。
   - `DirectionReadersDefs.c9_eq_c8` 中将未用模式变量 `a` 改为 `_`；`DirectionReadersStructure.min_base_len_block_three`、`min_base_len_open_ne_close_block` 中将未用解构绑定改为 `_`；`min_base_len_oscillation_nine` 原件已用下划线，该处只改所调下界引理名。

## 七步闸门读数与公理汇总（首轮头记录）

以下为第一轮提交头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2`（原基线 `acd29594bf85431ada5fe198b5e261c01bff5556`）的七步闸门历史记录（第二轮核验头 `027f207b` 追平主干后的七步读数见文末「第一轮核验与返修」一节）：

- 原基线提交：`acd29594bf85431ada5fe198b5e261c01bff5556`
- 首轮运行头提交：`e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2`
- 首轮 `git diff acd29594bf85431ada5fe198b5e261c01bff5556 e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2 | git patch-id --stable`：`15f2e8ce2789ce0a2aad55da23d48bd5d77ecc08`
- 总退出码：`0`（`FM RESULT GREEN 七步全绿`）

| 步 | 状态与耗时 | 读数（源自头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 运行 `gates.log`） |
|---|---|---|
| 1 precheck | GREEN，0.5s | `role=proof` |
| 2 fetch | GREEN，6.7s | 受信 840 个文件，内容 127 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树 |
| 3 auditor | GREEN，4.7s | `fm_audit` 构建成功（14 jobs），sha256=`f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369` |
| 4 headers | GREEN，0.1s | 127 个文件头 |
| 5 shape | GREEN，171.6s | 127 个文件分 33 组库导入，5195 条命令，122 个派生目标类节点；传递闭包 3426 个模块（含工具链）；1762 个外部模块通过 Lake 只读缓存核验 |
| 6 build | GREEN，96.6s | `lake build --wfail` 完成 3798 个任务；127 个模块都有产物，`.lake` 全部目录项合乎形状表 |
| 7 env | GREEN，7.0s | 127 个模块，3564 条锁行，声明锁零差分 |

逐条公理检查（仓外驱动 `check_axioms.lean`，覆盖全部 89 条新增公开定理与见证及 4 个 `DivFrame` 见证定义，共 93 项，退出码 0；返修后作者在提交前的返修工作区复跑，结果相同；12 个返修文件随后以相同内容提交并合并）：

- 89 条新增公开定理与见证：零依赖 2 条（`dir_flip_flip`、`dir_flip_inj`）；仅 `[propext]` 1 条（`depth0_close_eq_open`）；`[propext, Quot.sound]` 54 条；`[propext, Classical.choice, Quot.sound]` 32 条。
- 4 个 `DivFrame` 见证定义（`P33.frame_t`、`P49.frame_t`、`ChanTest.Fm2555JoinedFrameWitnesses.frame_t`、`ChanTest.Fm2555JoinedFrameWitnesses.frame_f`）：均为 `[propext, Classical.choice, Quot.sound]`。
- 零 `sorry`、零 `native_decide`、零自定义公理、零禁用词；返修后 126 项全限定声明名与 126 项简称检查均退出 0（0 失败）。

## 未做与未核实事项

- 本头不含 #2570 的 `decl` 改动。
- 深度至少 2 的逐规则可达性、深度 1 各规则最短长度及任意 `atDepth` 与子规则组合未穷举；严格共端同源情形的 C8/C9 分离、56 段同源帧及生产 Rust 读法未核实。正深度塔定理、任意深度 `noCap` 与 F2 第二层见证已入库。

## 第一轮核验与返修

第一轮非作者核验在头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2`（原基线 `acd29594bf85431ada5fe198b5e261c01bff5556`）上裁定 `BLOCK`：89 条公开定理与见证及 4 个 `DivFrame` 定义陈述保真、七步全绿，阻塞来自源码文档串与 PR 正文的十项问题；另有三条非阻塞备注。无需改动定理陈述或证明。

### 十项阻塞项与三条备注修订记录

下列行号括注「原 r1 -> 现行」，均只改文档串、模块头或 PR 正文：

1. **阻塞项 1（充分条件误写为必要条件）**：`DirectionReadersDefs.lean` 原 r1 `:26,:35,:39,:47,:116,:191,:230,:237,:275`（现行 `:26-27,:35-36,:40-41,:48,:122-123,:197,:236-237,:243-244,:281-282`），去除全部「仅当」「仅在」，改为说明取所列读取器组合时与主干逐点相等（活性假设为逻辑等价），五条定理给出充分条件、不主张唯一性，并保留各处原有参数与定理链接。
2. **阻塞项 2（接口与镜像前提写宽）**：`DirectionReadersDefs.lean` 原 r1 `:64`（现行 `:65`）改为说明接口返回 `Option Dir`，具体读取器决定何时返回 `none`，类型本身不约束界外读数；原 r1 `:134-136`（现行 `:140-142`）改为说明 C8 保留选定的离开读取器、不要求连接段方向、只要求窗内有实段通过力度判定，离开取收笔时相对主干只去掉连接方向门。`DirectionReadersStructure.lean` 原 r1 `:18-21`（现行 `:18-22`）改为分项说明（措辞在第二轮返修中再次订正，见下节）：在成对镜像分解上，触边读取器等变足以推出震荡点等变。参数化一类点假设离开与连接读取器等变，C8 只对离开读取器作此假设；C9 固定离开收笔与整窗净向，取 `P : Type`，不另设读取器等变前提。三条一类点定理还假设对应力度相等。
3. **阻塞项 3（平端见证写成普遍触发条件）**：`Fm2555StructureWitnesses.lean` 原 r1 `:31-32`（现行 `:31-32`）改为仅在具体深度 0 分解 `d0FlatDecomp` 上陈述买侧切点 3 的真假结果。
4. **阻塞项 4（反侧回归缺票面限定）**：`Fm2555MatrixAndExtraWitnesses.lean` 原 r1 `:17-19,:96-97`（现行 `:18-19,:97-98`）补明三组价格、侧别与切点是构造选择，不是原文实例复算，仅作回归，反侧分别 7、7、8 项全假，033 的塔合法但非规范；PR 正文概述同步校准。
5. **阻塞项 5（成核位置与分类结果分情形）**：`DirectionReadersReachability.lean` 原 r1 `:28-32,:523-525`（现行 `:28-32,:523-526`）改为写明若最早种子始于 `s` 则完成块终止于 `s + 3`，并对 `noCapRule` 区分零枢 `none`、单枢 `some .consolidation`、至少两枢时首对外缘不严格分离且分类为 `none`，三种情况都不是目标趋势。
6. **阻塞项 6（信号真值与读取器分开、不把定理外计算归给定理）**：`Fm2555CouplingWitnesses.lean` 原 r1 `:201-204`（现行 `:203-204`）改为按一买判定表述真假；`Fm2555TrendReachabilityWitnesses.lean` 原 r1 `:15-18`（现行 `:16-18`）改为写明第 1、2 组及 `cleanSplitRule` 的起笔、收笔、净价一买真假，另列第 1 组及 `cleanSplitRule` 的 C8 真，并写明 `P33.verified_t` 针对默认第 1 组。
7. **阻塞项 7（PR 名称检查、文档串与 `AllAxioms` 表述）**：已在 PR 正文订正 `IsDualDecomp` / `ReaderMirrorEquiv` / `readerVector` / `agreementRow` / `RowMin` 分类、候选指针范围、首轮与返修名称检查读数及 `AllAxioms.lean` 内容；并在 `DirectionReadersDefs.lean` 现行 `:78-108`（C3 至 C7 独立候选文档串）追加指向模块头五条主干组合定理的说明。四个简称失败处（`DirectionReadersDefs.lean` 原 `:322` -> 现 `:328` `exit`、`DirectionReadersReachability.lean:68` `completed`、`DirectionReadersReachability.lean` 原 `:755` -> 现 `:756` `u.dir`、`DirectionReadersStructure.lean` 的歧义 `dir_flip_inj`：原名见现行第 93 行，入库全名及主干等价式见第 94 行）分别改为 `Seg.exit`（并同步改 `Seg.entry`）、`StageLedger.completed`、`Seg.dir`、`Chan.Proofs.DirectionReadersStructure.dir_flip_inj`，重跑全限定名 126 项与简称 126 项检查均为 0 失败（退出码 0）。
8. **阻塞项 8（主干重叠对照）**：`DirectionReadersStructure.lean` 原 r1 `:88-94`（现行 `:90-95`）改为写明公开 `dir_flip_flip` 与测试道私有 `flip_flip` 同题异名，`dir_flip_inj` 取主干等价式的 `.mp`；PR 正文重叠对照表补全 `extendsWith` / `zZone_hull`、私有与公开区分、`RealEndpoints` 粗化引理与层对齐复用、`Fm10bExpandBranch` 与 `CanonicalTower.win_fields` 窗口重叠、`Closeout2320Witnesses.mkStepSeg` / 造路径夹具及 `oscillationWithDir` / `firstPointWithConnectorDir` 特例关系。
9. **阻塞项 9（适配改动清单与来源纠偏）**：已在 PR 正文「全部适配改动清单」补全 `Probe.lean:30` `tj`、`mkFPDecomp9` 推广与归并、各类夹具与诊断辅助改名/归并/移出、节变量与资源选项适配及 `min_base_len_oscillation_nine` 仅改所调下界引理名，并明列保留的 25 条私有引理。
10. **阻塞项 10（未核实边界）**：已在 PR 正文「未做与未核实事项」按核验口径改写。
11. **三条备注**：
    - 备注 1：`DirectionReadersReachability.lean` 原 r1 `:42,:755`（现行 `:42,:756`）将「即收笔方向」改为「此处指这四个输入段中末段的方向」；`DirectionReadersCoupling.lean` 原 r1 `:17-18`（现行 `:17-18`）写明「索引式要求后继存在，切点式另有 `0 < cut < d.steps.length`」。
    - 备注 2：性能表按平台分栏。Linux 读数绑定 `027f207b`，日志不含单模块 RSS；macOS 读数来自提交前的返修工作区，日志不记录运行头，其内存读数不代表 Linux 峰值。
    - 备注 3：在 `Fm2555StructureWitnesses.lean`（`:166-167,:225-226`）、`Fm2555TrendReachabilityWitnesses.lean`（`:74-75,:183-184`）、`Fm2555CouplingWitnesses.lean`（`:147-148,:248-249`）、`Fm2555BridgeFramesWitnesses.lean`（`:69-70,:172-173`）、`Fm2555JoinedFrameWitnesses.lean`（`:67-68`）的 `mkOsc` 与 `mkFP` 夹具文档串统一注明仅构造分解、本身不保证 `ValidDecomp` 或 `IsCanonical`。

### 全量文档串自查另改行

在 12 个新增文件的全部模块头与文档串中逐一排查限定词及定理外数字/真值声称，另改以下行（现行行号）：

- `DirectionReadersDefs.lean:42,358`：`c9_implies_c8` 说明补充 `P : Type` 限定，明确量化任意 `Decomposition`，不另加 `ValidDecomp` 前提。
- `DirectionReadersStructure.lean:39,381-382,452-453,524,545-546,741`：模块头「相邻两段」收紧为「相邻两有效段」；`firstPointWith_mirror`、`firstPointNoConnDir_mirror`、`c9_mirror` 文档串补齐「两侧力度在对应分解、对偶中枢和相同下标上相等」前提；`net_mirror` 与 `c9_mirror` 补齐 `P : Type` 限定；`agreement_exactRow` 只假设起笔和收笔均有值，同时覆盖 `a = b` 与 `a ≠ b`；第 741 行只在 `a ≠ b` 的子情形解释 C4、C5、C6，经塔提取的有效偶数块是该子情形的一例。
- `DirectionReadersReachability.lean:120-121`：`sameLevelSearchLead1_firstPoint_false` 同步按「若最早种子始于 `s`，该完成块终止于 `s + 3`」写法补全。
- `DirectionReadersCoupling.lean:16,86`：`firstPoint_buy_sell_disjoint` 将「单一离开读取器下」收紧为与签名一致的「同一组离开与连接读取器及力度判定下」。
- `Fm2555StructureWitnesses.lean:388-389,429-430`：`depth0_flat_price_ne_open` 与 `odd5_zigzag_lead_price_opp_open` 区分构造输入参数与定理合取项实际核验内容。
- `Fm2555OscReachabilityWitnesses.lean:19,217-218`：模块头「合法塔起收恒等」收紧为「合法塔有效段起收恒等」；`sameLevelSearchLead1_delegate_osc_11segs` 区分 11 段构造折线 `baseCB` 与定理实际合取项。
- `Fm2555TrendReachabilityWitnesses.lean:20,132-133,242,295-296,306-307`：33 段与 41 段定理文档串去除定理合取项未直接断言的「非退化」表述并补充 33 段合取项明细；37 段 `seeded_mayIncludeFirst_t_firstPoint_37segs` 删去定理合取项外的「入口 1276、出口 1300」并区分夹具长度与定理合取项，`seeded_mayIncludeFirst_f_firstPoint_37segs` 补列 `net = some .up`。
- `Fm2555CasesWitnesses.lean:22-23,27,187`：`case054_d1_all_agree` 删去定理合取项外的「末粗段 165 至 148」；`case033_d1_all_agree` 区分 28 段构造输入 `path033_d1` 与定理合取项。
- `Fm2555CouplingWitnesses.lean:15-16,18,22-23,80`：`osc_open_blocks_confirmed_witness` 按定理合取项准确写明 `tOscConfirm` 上收笔在线为真及两项确认买为真；`osc_next_restore_23segs` 标明切点行属构造输入；模块头 49 段条同步改为按一买判定表述并注明两枢区间由 `probe_conn_twoWindows` 核验。
- `Fm2555BridgeFramesWitnesses.lean:24`：将「两组见证表明单段方向门会在…」收紧为「在这两组见证上，单段方向门会在…」。

### 去注释一致核验与最终头七步闸门读数

- 剥除全部 Lean 行注释与嵌套块注释/文档串后，最终头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46` 的 12 个新增文件与第一轮头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 逐字相同（12/12 SHA-256 匹配），且相对新基线 `92813154b5a82427a9604cb2ee24a1e4dbe33925` 仅包含此 12 个文件。
- 返修提交：`67f766b0ade570bd85369203908e75318a83a669`
- 追平主干基线：`92813154b5a82427a9604cb2ee24a1e4dbe33925`（以合并提交 `027f207b` 追平单亲主干提交 `92813154`，未变基）
- 最终头：`027f207bdb0f78ee78cba0904287a7d8a34bcb46`
- 相对最终基线的稳定补丁号（`git diff 92813154b5a82427a9604cb2ee24a1e4dbe33925 027f207bdb0f78ee78cba0904287a7d8a34bcb46 | git patch-id --stable`）：`b8eb48d0c265c89959438a9f98d2283dcf1feeda`
- 七步闸门运行环境：OrbStack Linux，基线受信 `run.py`（blob `d369ce6938e0c117e27c57f63c84d4e900feab97`），依赖缓存独占写时复制副本，总退出码 `0`（`FM RESULT GREEN 七步全绿`），以下七步读数均出自最终头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46` 同一次运行 `gate.log`：

| 步 | 状态与耗时 | 读数（运行头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`，基线 `92813154b5a82427a9604cb2ee24a1e4dbe33925`） |
|---|---|---|
| 1 precheck | GREEN，0.5s | `role=proof` |
| 2 fetch | GREEN，8.6s | 受信 840 个文件，内容 127 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树 |
| 3 auditor | GREEN，4.7s | `fm_audit` 构建成功（14 jobs），sha256=`f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369` |
| 4 headers | GREEN，0.1s | 127 个文件头 |
| 5 shape | GREEN，156.5s | 127 个文件分 33 组库导入，5195 条命令，122 个派生目标类节点；传递闭包 3426 个模块（含工具链）；1762 个外部模块通过 Lake 只读缓存核验 |
| 6 build | GREEN，90.9s | `lake build --wfail` 完成 3798 个任务；127 个模块都有产物，`.lake` 全部目录项合乎形状表 |
| 7 env | GREEN，6.8s | 127 个模块，3564 条锁行，声明锁零差分 |

## 第二轮核验与返修（主控 Claude Fable 5.2 补记）

- 上一节里的「最终头」指作者返修后的头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`。
- 第二轮非作者核验（`gpt-6.2-astra`）在该头（基线 `92813154b5a82427a9604cb2ee24a1e4dbe33925`）上给出 `BLOCK`：89 条公开定理与见证、4 个帧定义保真；独立脚本确认 12 个文件剥除行注释、块注释与文档串后与首轮头逐字节相等；独立重做合并所得树与该头相同；七步闸门在独占依赖副本上全绿（127 个模块，3798 个任务，3564 条锁行，零差分）；独审另在该头实跑 126 项全名与 126 项简称检查，均退出 0。阻塞项八处，三处在源码文档串，五处在本正文。记录在分支 `wip/fm-pre-research-mirror` 提交 `d9195ed543609df88c5899e1baed0113b75e423b` 的 `pre-research/fm-pre-verify-2576-r2/`。
- 源码三处（主控，提交 `3c5aaef0a1008aedd2d4b403cdf5f78387840d69`，只改文档串与模块头）：
  1. `DirectionReadersStructure.lean` 模块头：原写「需要」「只需」不实，改为：在成对镜像分解上，触边读取器等变足以推出震荡点等变。参数化一类点假设离开与连接读取器等变，C8 只对离开读取器作此假设；C9 固定离开收笔与整窗净向，取 `P : Type`，不另设读取器等变前提。三条一类点定理还假设对应力度相等。核验者给了 Lean 反例：读取器在界外不等变，震荡信号仍对所有镜像分解、侧别与切点等变。
  2. `dir_flip_inj` 文档串：来源改写为研究稿原名 `Research2555.Structure.dir_flip_inj`，不再把入库名当作原稿名。
  3. `Fm2555JoinedFrameWitnesses`、`Fm2555TrendReachabilityWitnesses`、`Fm2555OscReachabilityWitnesses`：塔的总深度与所取分解的深度分开说，「深度 1 规范塔」改为「规范塔的深度 1 分解」（两座 79 段塔的切行数是 2，所取分解的深度是 1）。
- 本正文五处与两条备注：性能读数的统计范围与运行头（Linux 表内最高值与整次构建最高值分开；macOS 与名称检查是提交前在返修工作区的运行，日志不记录运行头）；`win_start_stop` 的行号；`probe_osc_grids` 与 `extra_sellAbsent` 不调用 10 段定理；公理汇总里两个帧的入库名；首轮备注不计入阻塞原因；`agreement_exactRow` 的前提。另已明确任意分解不加 `ValidDecomp` 前提，并注明 `027f207b` 以合并而非变基追平 `92813154`。
- 第二轮返修后的头是 `3c5aaef0a1008aedd2d4b403cdf5f78387840d69`（在 `027f207bdb0f78ee78cba0904287a7d8a34bcb46` 之上追加一个只改文档串的提交），基线仍为 `92813154b5a82427a9604cb2ee24a1e4dbe33925`，相对基线仍是同 12 个文件，`git patch-id --stable` 为 `35d7c79b57050de3cdf0e598118c0d1c8dd08083`。该头的七步闸门由第三轮非作者核验重跑。
- 第三轮非作者核验（`gpt-6.2-astra`）在头 `3c5aaef0a1008aedd2d4b403cdf5f78387840d69` 上确认源码返修通过：返修只改指定四个文件的模块头与文档串，12 个文件剥除注释与文档串后与第二轮核验头逐字节相等；六处「规范塔的深度 1 分解」均准确，`Fm2555CasesWitnesses` 里保留的两处「深度 1 规范塔示意」描述的 054 算例确实是单行塔，不必改；七步闸门在独占依赖副本上全绿（127 个模块，3798 项任务，3564 条锁行，声明锁零差分）。该轮裁定仍为 `BLOCK`，原因是本正文两项：性能表的说明仍称按提交分栏，实际按平台分栏；本节与上一节把读取器等变概括成各镜像定理的共同假设，而 `c9_mirror` 固定读法、没有读取器等变前提。两项已按核验给的文字订正，第 206、244 行已将 `027f207b` 明称为第二轮核验头；第一轮返修记录保留当时的称呼「最终头」，其含义见第 331 行；代码未动，头、基与 `patch_id` 不变。记录在分支 `wip/fm-pre-research-mirror` 提交 `0f4b50c3c93811481d3178b02e5d1e0ee7dfc99c` 的 `pre-research/fm-pre-verify-2576-r3/核验.md`。
- 追平（2026-12-07）：主干前进一个提交到 `fcaa14a160bbba3ed13806c229c2c3a16f1ff14c`（#2577，改 4 个 `rust/` 路径：`rust/src/bin/s_session_v2/content_publication.rs`、`rust/src/bin/s_session_v2/content_store.rs`、`rust/src/bin/s_session_v3/history.rs`、`rust/src/s_content/path.rs`）。主控以合并提交 `44cf3066cc750523b5e7755cb6bd0c717c571230`（父提交 `3c5aaef0a1008aedd2d4b403cdf5f78387840d69` 与 `fcaa14a160bbba3ed13806c229c2c3a16f1ff14c`）追平，无冲突。相对新基线仍是同 12 个文件、4993 行新增，`git patch-id --stable` 仍为 `35d7c79b57050de3cdf0e598118c0d1c8dd08083`；`formal_math` 目录的树对象在合并前后同为 `4d4afac810cef976af8de9b3edf68775afb90b93`。

作者模型：gemini-4-neon（第二轮返修提交与本节由主控 Claude Fable 5.2 所作）。
