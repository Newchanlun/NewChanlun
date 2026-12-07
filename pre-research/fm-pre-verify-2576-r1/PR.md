Refs #2570

## 概述

本 PR（角色 `proof`）完成票 #2570 的第一部分：将票 #2555（方向读取：连接段与触边段读起笔、收笔还是净价方向）的研究稿五份 Lean 文件（分支 `wip/fm-pre-research-mirror` 提交 `c69c700f105b4ad04398fdc94cb7c31ca4ee0484` 的 `Research2555/{Defs,Structure,Consistency,Reachability,Cases}.lean`，共 59 条公开定理与见证、33 条私有引理）与独审补证文件（提交 `30a8f191f565d5b55afc3a899ac11fb5007ebbc1` 的十四份补证文件与 `inventory/baseline/` 两份基线文件，共 30 条新增公开定理与见证、4 个 `DivFrame` 见证定义、22 条私有引理，以及 7 条基线定理与 1 条匿名 `example`）整理入库至 `formal_math/`，合计新增 12 个模块、4974 行、89 条公开定理与见证（另含 4 个 `DivFrame` 见证定义）、25 条私有引理。本 PR 不改动 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、lakefile、清单或工具链文件。票 #2570 第二部分（`decl`：受锁声明文档串与台账登记）不在本 PR 范围。

入库文档串全部按 #2555 结论评论（https://github.com/Newchanlun/NewChanlun/issues/2555#issuecomment-7470586337 ）与独审 `AUDIT.md` 订正表口径撰写：对 C1 至 C9 不写淘汰或唯一幸存；连接段与触边段写明原文未定、并列登记；离开段保留收笔写明为 #2320 裁定四既有裁定；研究稿三个数字化算例仅作回归并写明数字为构造选择、`tower033_cn` 合法但非规范塔；56 段极性错配见证写明价表 `hPol` 与粗段端价并非同一历史，只称函数输入上的极性错配。

## 文件清单、声明数与构建性能读数

下表沙箱 `lake build` 耗时取自提交 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 的完整七步运行日志 `gates.log`；独立 `lean` 耗时与 MaxRSS 取自同源 12 模块在本机 macOS Lean 4.36.0 严格编译日志 `local_compile.log`。单模块构建均远低于 2 分钟与 8 GiB 上限。

| 主干路径 | 命名空间 | 行数 | 公开定理与见证 | 私有引理 | 沙箱 `lake build` 耗时 | 独立 `lean` 耗时 | 独立 `lean` MaxRSS |
|---|---|---:|---:|---:|---:|---:|---:|
| `formal_math/Chan/Proofs/DirectionReadersDefs.lean` | `Chan.Proofs.DirectionReadersDefs` | 393 | 7 | 0 | 2.4s | 2.51s | 829.6 MiB |
| `formal_math/Chan/Proofs/DirectionReadersStructure.lean` | `Chan.Proofs.DirectionReadersStructure` | 1253 | 28 | 19 | 2.0s | 2.06s | 978.6 MiB |
| `formal_math/Chan/Proofs/DirectionReadersReachability.lean` | `Chan.Proofs.DirectionReadersReachability` | 854 | 6 | 6 | 1.6s | 1.74s | 913.3 MiB |
| `formal_math/Chan/Proofs/DirectionReadersCoupling.lean` | `Chan.Proofs.DirectionReadersCoupling` | 304 | 8 | 0 | 2.1s | 2.15s | 836.9 MiB |
| `formal_math/ChanTest/Fm2555StructureWitnesses.lean` | `ChanTest.Fm2555StructureWitnesses` | 473 | 7 | 0 | 1.1s | 1.31s | 849.3 MiB |
| `formal_math/ChanTest/Fm2555OscReachabilityWitnesses.lean` | `ChanTest.Fm2555OscReachabilityWitnesses` | 225 | 5 | 0 | 3.3s | 3.12s | 1098.2 MiB |
| `formal_math/ChanTest/Fm2555TrendReachabilityWitnesses.lean` | `ChanTest.Fm2555TrendReachabilityWitnesses` | 372 | 7 | 0 | 17s | 14.59s | 1864.9 MiB |
| `formal_math/ChanTest/Fm2555CasesWitnesses.lean` | `ChanTest.Fm2555CasesWitnesses` | 206 | 3 | 0 | 1.5s | 1.57s | 856.2 MiB |
| `formal_math/ChanTest/Fm2555CouplingWitnesses.lean` | `ChanTest.Fm2555CouplingWitnesses` | 322 | 4 | 0 | 11s | 8.54s | 1943.5 MiB |
| `formal_math/ChanTest/Fm2555MatrixAndExtraWitnesses.lean` | `ChanTest.Fm2555MatrixAndExtraWitnesses` | 155 | 7 | 0 | 1.8s | 1.81s | 1044.9 MiB |
| `formal_math/ChanTest/Fm2555BridgeFramesWitnesses.lean` | `ChanTest.Fm2555BridgeFramesWitnesses` | 249 | 4 | 0 | 7.4s | 6.65s | 1721.7 MiB |
| `formal_math/ChanTest/Fm2555JoinedFrameWitnesses.lean` | `ChanTest.Fm2555JoinedFrameWitnesses` | 168 | 3 | 0 | 10s | 8.44s | 1719.8 MiB |
| **合计** | **12 个新增模块** | **4974** | **89** | **25** | **最高 17s** | **最高 14.59s** | **最高 1943.5 MiB** |

注：`Fm2555BridgeFramesWitnesses` 另含 2 个 `DivFrame` 见证定义（`P33.frame_t`、`P49.frame_t`），`Fm2555JoinedFrameWitnesses` 另含 2 个 `DivFrame` 见证定义（`frame_t`、`frame_f`），已一并纳入逐条公理检查。

## 候选定义的放置方案与依据

按照票 #2570 做法条款及证明道不可导入测试道的门禁规则：

1. **一般性定理陈述直接依赖的候选定义**，放入 `Chan.Proofs.DirectionReadersDefs`（以及镜像和一致域结构体 `IsDualDecomp`、`ReaderMirrorEquiv`、`readerVector`、`agreementRow`、`RowMin` 放入 `Chan.Proofs.DirectionReadersStructure`），不进 `Chan/Defs/`：
   - `DirReader`、`readOpen`、`readClose`、`readPrice`、`readOpenClose`、`readOpenPrice`、`readClosePrice`、`readAllThree`
   - `firstPointWith`、`firstPointNoConnDir`、`firstPoint_noConnDir`、`net`、`c9`（主干现行：`Chan.Defs.Signal.firstPoint`；相等与关系见 `firstPointWith_main_eq`、`c9_implies_c8`、`c9_eq_c8`）
   - `oscillationPointWith`、`oscillationPoint_open`、`oscillationPoint_close`、`confirmedOscBuyWith`、`confirmedOscSellWith`（主干现行：`Chan.Defs.Signal.oscillationPoint`、`Chan.Defs.Signal.isConfirmedOscillationBuy`、`Chan.Defs.Signal.isConfirmedOscillationSell`；相等见 `oscillationPointWith_main_eq`、`confirmedOscBuyWith_main_eq`、`confirmedOscSellWith_main_eq`）
   - `LivenessHypWith`（主干现行：`Chan.Hypotheses.LivenessHyp`；等价见 `livenessHypWith_main_iff`）
2. **仅供见证使用的候选定义与简写**，放入 `ChanTest.Fm2555StructureWitnesses`，不进 `Chan/Defs/` 也不进 `Chan/Proofs/`：
   - `readPriceBiasUp`（平端偏多反例专用）
   - `firstPointConn`、`firstPoint_open`、`firstPoint_close`、`firstPoint_price`、`firstPoint_openClose`、`firstPoint_openPrice`、`firstPoint_closePrice`、`firstPoint_allThree`
   - `oscillationPoint_price`、`oscillationPoint_openClose`、`oscillationPoint_openPrice`、`oscillationPoint_closePrice`、`oscillationPoint_allThree`
   - `LivenessHyp_open`、`LivenessHyp_close`、`LivenessHyp_price`、`LivenessHyp_allThree`
3. 每处候选定义文档串均写明为 #2555 未落地候选读法并指向主干现行声明与对应相等定理；全部 125 个文档串全限定声明名与模块作用域简称均已在仓外经 Lean `#check` 核验。

## 逐条去向表

### 一、研究稿五份（`c69c700f105b4ad04398fdc94cb7c31ca4ee0484`，`Research2555/`）

| 来源文件与行号 | 可见性 | 来源名 | 去向路径与行号 | 去向名或处置理由 |
|---|---|---|---|---|
| `Defs.lean:108` | 公开 | `Research2555.firstPointWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:160` | `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq` |
| `Defs.lean:167` | 公开 | `Research2555.oscillationPointWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:205` | `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq` |
| `Defs.lean:207` | 公开 | `Research2555.confirmedOscBuyWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:246` | `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq` |
| `Defs.lean:217` | 公开 | `Research2555.confirmedOscSellWith_main_eq` | `Chan/Proofs/DirectionReadersDefs.lean:259` | `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq` |
| `Defs.lean:248` | 公开 | `Research2555.livenessHypWith_main_iff` | `Chan/Proofs/DirectionReadersDefs.lean:294` | `Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff` |
| `Structure.lean:44` | 公开 | `Research2555.Structure.dir_flip_flip` | `Chan/Proofs/DirectionReadersStructure.lean:90` | `Chan.Proofs.DirectionReadersStructure.dir_flip_flip` |
| `Structure.lean:46` | 公开 | `Research2555.Structure.dir_flip_inj` | `Chan/Proofs/DirectionReadersStructure.lean:94` | `Chan.Proofs.DirectionReadersStructure.dir_flip_inj`（证明体直接引用 `Chan.Proofs.InterfaceLaws.dir_flip_inj`） |
| `Structure.lean:49` | 公开 | `Research2555.Structure.readOpen_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:98` | `Chan.Proofs.DirectionReadersStructure.readOpen_mirror` |
| `Structure.lean:57` | 公开 | `Research2555.Structure.readClose_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:107` | `Chan.Proofs.DirectionReadersStructure.readClose_mirror` |
| `Structure.lean:61` | 公开 | `Research2555.Structure.readPrice_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:112` | `Chan.Proofs.DirectionReadersStructure.readPrice_mirror` |
| `Structure.lean:71` | 私有 | `Research2555.Structure.option_map_eq_some_iff_flip` | `Chan/Proofs/DirectionReadersStructure.lean:122` | `Chan.Proofs.DirectionReadersStructure.option_map_eq_some_iff_flip` |
| `Structure.lean:79` | 公开 | `Research2555.Structure.readOpenClose_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:131` | `Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror` |
| `Structure.lean:91` | 公开 | `Research2555.Structure.readOpenPrice_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:144` | `Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror` |
| `Structure.lean:103` | 公开 | `Research2555.Structure.readClosePrice_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:157` | `Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror` |
| `Structure.lean:115` | 公开 | `Research2555.Structure.readAllThree_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:170` | `Chan.Proofs.DirectionReadersStructure.readAllThree_mirror` |
| `Structure.lean:130` | 私有 | `Research2555.Structure.bar_eq` | 未单列（由主干替代） | 改由 `Chan.Proofs.InterfaceLaws.dual_core` 与 `zZone_dual` 替代，不再需要 |
| `Structure.lean:134` | 私有 | `Research2555.Structure.ahead_dual` | `Chan/Proofs/DirectionReadersStructure.lean:185` | `Chan.Proofs.DirectionReadersStructure.ahead_dual` |
| `Structure.lean:138` | 私有 | `Research2555.Structure.edge_dual` | `Chan/Proofs/DirectionReadersStructure.lean:189` | `Chan.Proofs.DirectionReadersStructure.edge_dual` |
| `Structure.lean:142` | 私有 | `Research2555.Structure.dualCenter_core` | 未单列（复用主干） | 直接复用 `Chan.Proofs.InterfaceLaws.dual_core` |
| `Structure.lean:148` | 私有 | `Research2555.Structure.dualCenter_stop` | 未单列（复用主干） | 直接复用 `Chan.Proofs.InterfaceLaws.dual_stop` |
| `Structure.lean:151` | 私有 | `Research2555.Structure.dualCenter_extendsWith` | `Chan/Proofs/DirectionReadersStructure.lean:193` | `Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`（证明体复用 `dual_core` 与 `dualBar_overlaps`） |
| `Structure.lean:157` | 私有 | `Research2555.Structure.decide_eq_of_iff` | `Chan/Proofs/DirectionReadersStructure.lean:199` | `Chan.Proofs.DirectionReadersStructure.decide_eq_of_iff` |
| `Structure.lean:163` | 私有 | `Research2555.Structure.dualDecomp_prices?` | `Chan/Proofs/DirectionReadersStructure.lean:205` | `Chan.Proofs.DirectionReadersStructure.dualDecomp_prices?` |
| `Structure.lean:180` | 私有 | `Research2555.Structure.dualDecomp_recent` | `Chan/Proofs/DirectionReadersStructure.lean:222` | `Chan.Proofs.DirectionReadersStructure.dualDecomp_recent` |
| `Structure.lean:190` | 私有 | `Research2555.Structure.dualDecomp_phaseAt` | `Chan/Proofs/DirectionReadersStructure.lean:232` | `Chan.Proofs.DirectionReadersStructure.dualDecomp_phaseAt` |
| `Structure.lean:216` | 公开 | `Research2555.Structure.oscillationPointWith_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:260` | `Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror` |
| `Structure.lean:250` | 私有 | `Research2555.Structure.dualCenter_zSegs` | 未单列（复用主干） | 主干 `Chan.Proofs.InterfaceLaws.zSegs_dual` 已覆盖并经 `zZone_dual` 复用 |
| `Structure.lean:272` | 私有 | `Research2555.Structure.coreHull_eq` | 未单列（复用主干） | 由 `Chan.Proofs.InterfaceLaws.zZone_dual` 替代，不再需要 |
| `Structure.lean:276` | 私有 | `Research2555.Structure.hullStep_dual` | 未单列（复用主干） | 由 `Chan.Proofs.InterfaceLaws.zZone_dual` 替代，不再需要 |
| `Structure.lean:283` | 私有 | `Research2555.Structure.foldl_dualBar` | 未单列（复用主干） | 由 `Chan.Proofs.InterfaceLaws.zZone_dual` 替代，不再需要 |
| `Structure.lean:291` | 私有 | `Research2555.Structure.dualCenter_zZone_hull` | `Chan/Proofs/DirectionReadersStructure.lean:294` | `Chan.Proofs.DirectionReadersStructure.dualCenter_zZone_hull`（证明体直接引用 `zZone_dual`） |
| `Structure.lean:302` | 私有 | `Research2555.Structure.gapUp_dualBar` | `Chan/Proofs/DirectionReadersStructure.lean:299` | `Chan.Proofs.DirectionReadersStructure.gapUp_dualBar` |
| `Structure.lean:306` | 私有 | `Research2555.Structure.gapDown_dualBar` | `Chan/Proofs/DirectionReadersStructure.lean:303` | `Chan.Proofs.DirectionReadersStructure.gapDown_dualBar` |
| `Structure.lean:310` | 私有 | `Research2555.Structure.classifyTrend_dual` | `Chan/Proofs/DirectionReadersStructure.lean:307` | `Chan.Proofs.DirectionReadersStructure.classifyTrend_dual` |
| `Structure.lean:364` | 私有 | `Research2555.Structure.any_eq_of_map_eq` | `Chan/Proofs/DirectionReadersStructure.lean:361` | `Chan.Proofs.DirectionReadersStructure.any_eq_of_map_eq` |
| `Structure.lean:382` | 公开 | `Research2555.Structure.firstPointWith_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:381` | `Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror` |
| `Structure.lean:451` | 公开 | `Research2555.Structure.firstPointNoConnDir_mirror` | `Chan/Proofs/DirectionReadersStructure.lean:452` | `Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror` |
| `Structure.lean:517` | 公开 | `Research2555.Structure.readPriceBiasUp_not_mirror` | `ChanTest/Fm2555StructureWitnesses.lean:317` | `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirror` |
| `Structure.lean:531` | 公开 | `Research2555.Structure.depth0_close_eq_open` | `Chan/Proofs/DirectionReadersStructure.lean:621` | `Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open` |
| `Structure.lean:536` | 公开 | `Research2555.Structure.depth0_openClose_eq_open` | `Chan/Proofs/DirectionReadersStructure.lean:627` | `Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open` |
| `Structure.lean:545` | 公开 | `Research2555.Structure.seg_priceDir?_eq_open_iff` | `Chan/Proofs/DirectionReadersStructure.lean:637` | `Chan.Proofs.DirectionReadersStructure.seg_priceDir?_eq_open_iff` |
| `Structure.lean:575` | 公开 | `Research2555.Structure.segment_toSeg_priceDir?` | `Chan/Proofs/DirectionReadersStructure.lean:668` | `Chan.Proofs.DirectionReadersStructure.segment_toSeg_priceDir?` |
| `Structure.lean:591` | 公开 | `Research2555.Structure.depth0_all_seven_agree_of_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:685` | `Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned` |
| `Structure.lean:639` | 公开 | `Research2555.Structure.depth0_flat_price_ne_open` | `ChanTest/Fm2555StructureWitnesses.lean:389` | `ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open` |
| `Structure.lean:656` | 私有 | `Research2555.Structure.altSeq_dir_period` | `Chan/Proofs/DirectionReadersStructure.lean:761` | `Chan.Proofs.DirectionReadersStructure.altSeq_dir_period` |
| `Structure.lean:686` | 私有 | `Research2555.Structure.mapM_coarsen_len_get` | `Chan/Proofs/DirectionReadersStructure.lean:791` | `Chan.Proofs.DirectionReadersStructure.mapM_coarsen_len_get` |
| `Structure.lean:709` | 私有 | `Research2555.Structure.stage_ascend_dir_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:814` | `Chan.Proofs.DirectionReadersStructure.stage_ascend_dir_aligned` |
| `Structure.lean:762` | 私有 | `Research2555.Structure.realize_len_eq` | `Chan/Proofs/DirectionReadersStructure.lean:867` | `Chan.Proofs.DirectionReadersStructure.realize_len_eq` |
| `Structure.lean:782` | 私有 | `Research2555.Structure.ascend_raw_eq` | `Chan/Proofs/DirectionReadersStructure.lean:887` | `Chan.Proofs.DirectionReadersStructure.ascend_raw_eq` |
| `Structure.lean:795` | 私有 | `Research2555.Structure.realize_dir_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:900` | `Chan.Proofs.DirectionReadersStructure.realize_dir_aligned` |
| `Structure.lean:864` | 公开 | `Research2555.Structure.tower_open_close_iff_odd` | `Chan/Proofs/DirectionReadersStructure.lean:972` | `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` |
| `Structure.lean:970` | 公开 | `Research2555.Structure.tower_seam_alternates` | `Chan/Proofs/DirectionReadersStructure.lean:1084` | `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` |
| `Structure.lean:991` | 公开 | `Research2555.Structure.tower_all_seven_agree_on_odd_aligned` | `Chan/Proofs/DirectionReadersStructure.lean:1109` | `Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned` |
| `Structure.lean:1035` | 公开 | `Research2555.Structure.odd3_zigzag_flat_price_ne_open` | `ChanTest/Fm2555StructureWitnesses.lean:412` | `ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open` |
| `Structure.lean:1054` | 公开 | `Research2555.Structure.odd5_zigzag_lead_price_opp_open` | `ChanTest/Fm2555StructureWitnesses.lean:430` | `ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open` |
| `Structure.lean:1071` | 公开 | `Research2555.Structure.shortest4_all_three_distinct` | `ChanTest/Fm2555StructureWitnesses.lean:448` | `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct` |
| `Structure.lean:1084` | 公开 | `Research2555.Structure.shortest4_open_eq_price_ne_close` | `ChanTest/Fm2555StructureWitnesses.lean:464` | `ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close` |
| `Structure.lean:1092` | 公开 | `Research2555.Structure.min_base_len_open_ne_close_block` | `Chan/Proofs/DirectionReadersStructure.lean:1157` | `Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block` |
| `Structure.lean:1107` | 公开 | `Research2555.Structure.min_base_len_oscillation_open_ne_close` | `Chan/Proofs/DirectionReadersStructure.lean:1218` | `Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close` |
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
| `Reachability.lean:507` | 公开 | `Research2555.Reachability.noCap_firstPoint_false` | `Chan/Proofs/DirectionReadersReachability.lean:526` | `Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false` |
| `Reachability.lean:747` | 公开 | `Research2555.Reachability.searchLead_zigzag_len4_price_eq_close` | `Chan/Proofs/DirectionReadersReachability.lean:756` | `Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close` |
| `Reachability.lean:928` | 公开 | `Research2555.Reachability.sameLevel0_osc_flat_9segs` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:65` | `ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs` |
| `Reachability.lean:948` | 公开 | `Research2555.Reachability.noCap_osc_13segs` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:88` | `ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs` |
| `Reachability.lean:1080` | 公开 | `Research2555.Reachability.sameLevelSearchLead0_osc_10segs` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:167` | `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs` |
| `Reachability.lean:1089` | 公开 | `Research2555.Reachability.carryNine_all8_and_cleanSplit_osc_reachable` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:178` | `ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable` |
| `Reachability.lean:1209` | 公开 | `Research2555.Reachability.carryNine_default_and_cleanSplit_firstPoint_33segs` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:132` | `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs` |
| `Reachability.lean:1317` | 公开 | `Research2555.Reachability.carryNine_requireEntry_all4_firstPoint_41segs` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:240` | `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs` |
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
| `Consistency.lean:491` | 公开 | `Research2555.Consistency.conn_open_price_vs_close_witness` | `ChanTest/Fm2555CouplingWitnesses.lean:204` | `ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness` |
| `Consistency.lean:596` | 公开 | `Research2555.Consistency.leave_open_vs_divJudge_polarity_witness` | `ChanTest/Fm2555CouplingWitnesses.lean:314` | `ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness` |
| `Cases.lean:59` | 公开 | `Research2555.Cases.case054_d0_all_agree` | `ChanTest/Fm2555CasesWitnesses.lean:76` | `ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree`（回归） |
| `Cases.lean:105` | 公开 | `Research2555.Cases.case054_d1_all_agree` | `ChanTest/Fm2555CasesWitnesses.lean:124` | `ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree`（回归） |
| `Cases.lean:172` | 公开 | `Research2555.Cases.case033_d1_all_agree` | `ChanTest/Fm2555CasesWitnesses.lean:192` | `ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree`（回归） |

### 二、独审补证十四份（`30a8f191f565d5b55afc3a899ac11fb5007ebbc1`，`pre-research/fm-pre-2555-audit/`）

| 来源文件与行号 | 可见性 | 来源名 | 去向路径与行号 | 去向名或处置理由 |
|---|---|---|---|---|
| `Agreement.lean:17` | 公开 | `Audit2555.Agreement.exactRow` | `Chan/Proofs/DirectionReadersStructure.lean:740` | `Chan.Proofs.DirectionReadersStructure.agreement_exactRow` |
| `AllAxioms.lean:1-80` | 脚本 | 仅含 `#print axioms` | 不入库 | 入库文件禁留裸 `#print axioms`；已由仓外 `check_axioms.lean` 对全部 89 条新增公开定理与 4 个 `DivFrame` 见证复核 |
| `Bounds.lean:9` | 公开 | `Audit2555.Bounds.three` | `Chan/Proofs/DirectionReadersStructure.lean:1145` | `Chan.Proofs.DirectionReadersStructure.min_base_len_block_three` |
| `Bounds.lean:15` | 公开 | `Audit2555.Bounds.oscBounds` | `Chan/Proofs/DirectionReadersStructure.lean:1174` | `Chan.Proofs.DirectionReadersStructure.oscillationPointWith_cut_bounds` |
| `Bounds.lean:32` | 公开 | `Audit2555.Bounds.nine` | `Chan/Proofs/DirectionReadersStructure.lean:1199` | `Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine` |
| `BridgeFrames.lean:17` | 公开 | `Audit2555.BridgeFrames.P33.history` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:58` | `ChanTest.Fm2555BridgeFramesWitnesses.P33.history` |
| `BridgeFrames.lean:82` | 公开 `def` | `Audit2555.BridgeFrames.P33.frame_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:128` | `ChanTest.Fm2555BridgeFramesWitnesses.P33.frame_t` |
| `BridgeFrames.lean:90` | 公开 | `Audit2555.BridgeFrames.P33.verified_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:140` | `ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t` |
| `BridgeFrames.lean:106` | 公开 | `Audit2555.BridgeFrames.P49.history` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:160` | `ChanTest.Fm2555BridgeFramesWitnesses.P49.history` |
| `BridgeFrames.lean:171` | 公开 `def` | `Audit2555.BridgeFrames.P49.frame_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:230` | `ChanTest.Fm2555BridgeFramesWitnesses.P49.frame_t` |
| `BridgeFrames.lean:179` | 公开 | `Audit2555.BridgeFrames.P49.verified_t` | `ChanTest/Fm2555BridgeFramesWitnesses.lean:242` | `ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t` |
| `Delegate.lean:8` | 私有 | `Audit2555.Delegate.win_start_stop` | 未单列（去重内联） | 与 `Reachability.lean:328` 同题，夹具中已内联至 `Fm2555StructureWitnesses.mkOscDecompCompleted` |
| `Delegate.lean:97` | 公开 | `Audit2555.Delegate.concrete` | `ChanTest/Fm2555OscReachabilityWitnesses.lean:219` | `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs` |
| `Domain.lean:6` | 公开 | `Audit2555.Domain.c9ImpliesC8` | `Chan/Proofs/DirectionReadersDefs.lean:354` | `Chan.Proofs.DirectionReadersDefs.c9_implies_c8` |
| `Domain.lean:16` | 公开 | `Audit2555.Domain.c9EqC8` | `Chan/Proofs/DirectionReadersDefs.lean:368` | `Chan.Proofs.DirectionReadersDefs.c9_eq_c8` |
| `Extra.lean:11` | 公开 | `Audit2555.Extra.negativeCases` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:98` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases` |
| `Extra.lean:15` | 公开 | `Audit2555.Extra.sellAbsent` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:106` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_sellAbsent` |
| `Extra.lean:27` | 公开 | `Audit2555.Extra.table` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:129` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_combinationTable` |
| `Extra.lean:31` | 公开 | `Audit2555.Extra.f2Deep` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:140` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep` |
| `Extra.lean:39` | 公开 | `Audit2555.Extra.independentHistory` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:148` | `ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory` |
| `Joined.lean:11` | 公开 | `Audit2555.Joined.history` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:332` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history` |
| `Joined.lean:73` | 公开 | `Audit2555.Joined.witness_t` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:357` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs` |
| `Joined.lean:81` | 公开 | `Audit2555.Joined.witness_f` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:366` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs` |
| `JoinedFrame.lean:13` | 公开 | `Audit2555.JoinedFrame.history` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:56` | `ChanTest.Fm2555JoinedFrameWitnesses.history` |
| `JoinedFrame.lean:79` | 公开 `def` | `Audit2555.JoinedFrame.frame_t` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:129` | `ChanTest.Fm2555JoinedFrameWitnesses.frame_t` |
| `JoinedFrame.lean:87` | 公开 | `Audit2555.JoinedFrame.verified_t` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:141` | `ChanTest.Fm2555JoinedFrameWitnesses.verified_t` |
| `JoinedFrame.lean:96` | 公开 `def` | `Audit2555.JoinedFrame.frame_f` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:151` | `ChanTest.Fm2555JoinedFrameWitnesses.frame_f` |
| `JoinedFrame.lean:104` | 公开 | `Audit2555.JoinedFrame.verified_f` | `ChanTest/Fm2555JoinedFrameWitnesses.lean:163` | `ChanTest.Fm2555JoinedFrameWitnesses.verified_f` |
| `Mirror9.lean:10-215` | 私有（20 条） | `option_map_eq_some_iff_flip`、`bar_eq`、`ahead_dual`、`edge_dual`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_extendsWith`、`decide_eq_of_iff`、`dualDecomp_prices?`、`dualDecomp_recent`、`dualDecomp_phaseAt`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`、`dualCenter_zZone_hull`、`gapUp_dualBar`、`gapDown_dualBar`、`classifyTrend_dual`、`any_eq_of_map_eq` | 未单列（去重复用） | 全部为 `Structure.lean` 同名私有引理副本；将 `c9_mirror` 置入 `DirectionReadersStructure` 后共享同一套私有引理及主干 `InterfaceLaws` 声明，零重复 |
| `Mirror9.lean:234` | 公开 | `Audit2555.Mirror9.c9Mirror` | `Chan/Proofs/DirectionReadersStructure.lean:545` | `Chan.Proofs.DirectionReadersStructure.c9_mirror` |
| `More.lean:24` | 公开 | `Audit2555.More.biasNotMirror` | `ChanTest/Fm2555StructureWitnesses.lean:345` | `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv` |
| `More.lean:34` | 公开 | `Audit2555.More.netMirror` | `Chan/Proofs/DirectionReadersStructure.lean:524` | `Chan.Proofs.DirectionReadersStructure.net_mirror` |
| `Next.lean:8` | 私有 | `Audit2555.Next.win_ss_local` | 未单列（去重内联） | 与 `Reachability.lean:328` 同题，夹具中已内联至 `Fm2555StructureWitnesses.mkOscDecomp` |
| `Next.lean:72` | 公开 | `Audit2555.Next.restore` | `ChanTest/Fm2555CouplingWitnesses.lean:114` | `ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs` |
| `Probe.lean:46` | 公开 | `Audit2555.grids` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:63` | `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids`（原文件裸 `#eval` 不入库） |
| `Probe.lean:47` | 公开 | `Audit2555.twoWindows` | `ChanTest/Fm2555MatrixAndExtraWitnesses.lean:80` | `ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows` |
| `Seeded.lean:70` | 公开 | `Audit2555.Seeded.witness_t` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:294` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs` |
| `Seeded.lean:78` | 公开 | `Audit2555.Seeded.witness_f` | `ChanTest/Fm2555TrendReachabilityWitnesses.lean:305` | `ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs` |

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

## 与主干已有声明的重叠对照（含私有辅助引理）

| 新增侧声明 | 主干已有声明 | 关系与处理 |
|---|---|---|
| `Chan.Proofs.DirectionReadersStructure.dir_flip_inj` | `Chan.Proofs.InterfaceLaws.dir_flip_inj` | 同题（主干为双向 `↔`，新增侧保留研究稿单向签名 `{x y : Dir} (h : x.flip = y.flip) : x = y`）；证明体直接引用 `(Chan.Proofs.InterfaceLaws.dir_flip_inj x y).mp h`，不重证 |
| `Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`（私有）与 `dualCenter_zZone_hull`（私有） | `Chan.Proofs.InterfaceLaws.dual_core`、`dual_stop`、`dualBar_overlaps`、`zSegs_dual`、`zZone_dual` | 同题；删去原稿 7 条重复私有引理（`bar_eq`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`），全部直接复用主干 `InterfaceLaws` 声明 |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` | `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` | 不同题但局部复用：`tower_open_close_iff_odd` 证明体显式调用 `ofTowerStage_closingDir_eq` 将 `d.closingDir?` 改写为 `t.closingDir? (n + 1)` |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、`tower_seam_alternates` 及私有 `altSeq_dir_period`、`dir_flip_flip` | `ChanTest.Fm10bParity.O1`、`O2` 及私有 `dir_period`、`flip_flip` | 不同题：`O1` 刻画单个 `CutRow` 非末块奇偶与上层起笔交替的等价，`O2` 为底层奇长切片首末同向单向蕴含；本组定理将底层两端绑定到经塔提取的正深度 `Decomposition` 与 `closingDir?` 并覆盖末块及跨块收起接缝。私有 `altSeq_dir_period` 与 `dir_flip_flip` 分别对应 `Fm10bParity` 的私有 `dir_period` 与 `flip_flip`（证明道不导入测试道，保留） |
| `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs` | `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`、`oscillationTower_canonical_valid` | 同源 10 段路径与规则、陈述不同：主干以局部 `oscillationWithDir` 陈述，新增条对接 #2555 参数化读取器接口并显式断言 `length = 10`（配对 10 段下界）且供矩阵见证 `probe_osc_grids`、`extra_sellAbsent` 使用，保留并在文档串注明重叠 |
| `ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs` | `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable` | 有交集不同题：主干 86 段覆盖 `carryNineRule` 组 5，本见证以 41 段同时覆盖 `requireEntry` 全部四组（组 3 至 6） |
| `ChanTest.Fm2555TrendReachabilityWitnesses` 与 `Fm2555BridgeFramesWitnesses` 的一买翻转见证 | `ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry` | 不同题：主干为手构深度 1 分解（未调用 `ofTowerStage?`）修改单段起笔方向，新增各条均为真实规范塔经 `ofTowerStage?` 提取（含同一历史绑定 `DivFrame` 接主干真实 `divJudge`） |
| `Chan.Proofs.DirectionReadersDefs.firstPointWith` | `Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith` | 同名异义且分属不同命名空间：前者参数化离开段与连接段方向读取器（#2555），后者参数化小转大接线（#2556） |

## 全部适配改动清单

全部 89 条新增公开定理与见证的陈述与研究稿或独审原件逐条一致，未弱化结论、未加强前提、未替换被证对象。所作适配改动逐项如下：

1. **模块头与命名空间规范化**：全部 12 个文件按主干模块制改写为 `module`、精确 `public import`、`@[expose] public section`；移除研究稿与独审原件中全部裸 `#print axioms` 与 `#eval`。
2. **复用主干证明体与删除重复私有引理**：
   - `DirectionReadersStructure.dir_flip_inj` 证明体改为直接调用 `(Chan.Proofs.InterfaceLaws.dir_flip_inj x y).mp h`。
   - `DirectionReadersStructure` 的 `dualCenter_extendsWith`、`dualCenter_zZone_hull`、`dualDecomp_phaseAt`、`oscillationPointWith_mirror`、`firstPointWith_mirror`、`firstPointNoConnDir_mirror`、`c9_mirror` 改为复用 `Chan.Proofs.InterfaceLaws` 的 `dual_core`、`dual_stop`、`dualBar_overlaps`、`zZone_dual`，删除原稿 7 条重复私有引理（`bar_eq`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`）及私有辅助定义 `dualCoreHull`、`hullStep`；`Mirror9.lean` 复写的 20 条私有引理与 `Structure.lean` 合并去重。
   - `DirectionReadersStructure.tower_open_close_iff_odd` 证明体调用 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` 改写 `readClose`。
3. **消除测试夹具重复与模块制可见性适配**：
   - 合并去重 `Consistency.lean`、`Delegate.lean`、`Next.lean` 中重复的私有引理 `win_ss_local`、`win_start_stop` 与夹具 `mkOsc4Decomp`、`mkOscDecompCompleted`，统一收敛至 `ChanTest.Fm2555StructureWitnesses.mkOscDecomp` 与 `mkOscDecompCompleted`（将窗口起止性质直接内联为局部 `have hw` 以满足 `@[expose] public def` 不可引用 `private` 声明的 Lean 4.36 模块制要求）。
   - 因 `@[expose] public def` 不可引用 `private def`，将以下仅供见证构造使用的夹具定义改为所在 `ChanTest` 模块内的公开定义并附测试夹具文档串：`Fm2555TrendReachabilityWitnesses.mkFPDecomp9`、`mkFPDecompReq`；`Fm2555CouplingWitnesses.mkFP10Int`、`pricePot`、`dispRecipe`、`mkFP10Q`；`Fm2555BridgeFramesWitnesses.pot`、`P33.mkFPDecomp`、`P49.mkFPDecomp`；`Fm2555JoinedFrameWitnesses.pot`、`mkFPDecomp`。原稿 `Fm2555StructureWitnesses` 中的多态 `trueJudge` 替代各文件重复定义的 `trueJudgeInt`、`trueJudge`、`tj`。
4. **宇宙与未用绑定微调（不改陈述）**：
   - `DirectionReadersDefs` 中 `ParameterizedSignals` 节由隐式 `Type _` 统一为显式 `universe u` 的 `Type u`，与原签名等价。
   - `DirectionReadersDefs.c9_eq_c8` 中将未用模式变量 `a` 改为 `_`；`DirectionReadersStructure.min_base_len_block_three`、`min_base_len_open_ne_close_block`、`min_base_len_oscillation_nine` 中将未用解构绑定改为 `_`，以通过 `-Dlinter.unusedVariables=true -DwarningAsError=true`。

## 七步闸门读数与公理汇总

完整七步闸门运行于 OrbStack Linux，使用基线受信 `run.py`（blob `d369ce6938e0c117e27c57f63c84d4e900feab97`）、只读包缓存与分支名 `proof/2570-direction-readers`。

- 基线提交：`acd29594bf85431ada5fe198b5e261c01bff5556`
- 运行头提交：`e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2`
- `git diff acd29594bf85431ada5fe198b5e261c01bff5556 e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2 | git patch-id --stable`：`15f2e8ce2789ce0a2aad55da23d48bd5d77ecc08`
- 总退出码：`0`（`FM RESULT GREEN 七步全绿`）

| 步 | 状态与耗时 | 读数（源自同次运行 `gates.log`） |
|---|---|---|
| 1 precheck | GREEN，0.5s | `role=proof` |
| 2 fetch | GREEN，6.7s | 受信 840 个文件，内容 127 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树 |
| 3 auditor | GREEN，4.7s | `fm_audit` 构建成功（14 jobs），sha256=`f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369` |
| 4 headers | GREEN，0.1s | 127 个文件头 |
| 5 shape | GREEN，171.6s | 127 个文件分 33 组库导入，5195 条命令，122 个派生目标类节点；传递闭包 3426 个模块（含工具链）；1762 个外部模块通过 Lake 只读缓存核验 |
| 6 build | GREEN，96.6s | `lake build --wfail` 完成 3798 个任务；127 个模块都有产物，`.lake` 全部目录项合乎形状表 |
| 7 env | GREEN，7.0s | 127 个模块，3564 条锁行，声明锁零差分 |

逐条公理检查（仓外驱动 `check_axioms.lean`，覆盖全部 89 条新增公开定理与见证及 4 个 `DivFrame` 见证定义，共 93 项，退出码 0）：

- 89 条新增公开定理与见证：零依赖 2 条（`dir_flip_flip`、`dir_flip_inj`）；仅 `[propext]` 1 条（`depth0_close_eq_open`）；`[propext, Quot.sound]` 54 条；`[propext, Classical.choice, Quot.sound]` 32 条。
- 4 个 `DivFrame` 见证定义（`P33.frame_t`、`P49.frame_t`、`JoinedFrame.frame_t`、`JoinedFrame.frame_f`）：均为 `[propext, Classical.choice, Quot.sound]`。
- 零 `sorry`、零 `native_decide`、零自定义公理、零禁用词；125 个文档串全限定声明名与 11 项示例数值断言均已由仓外 Lean 核验通过。

## 未做与未核实事项

- 票 #2570 第二部分（角色 `decl`：修改 `Chan/Defs/` 文档串与 `formalization.yaml`、`HISTORY.md` 台账登记）未做，留待后续独立 `decl` PR。
- 延续 #2555 结论的未核实边界：更高深度（深度 2 及以上）情形、单条规则各自最短分歧长度、严格共端且同一历史绑定范围内 C8 与 C9 是否分离、56 段离开段极性错配的同一历史绑定 `DivFrame` 版本，以及生产 Rust 引擎对应读法，均未在本 PR 范围内补证或核对。

作者模型：gemini-4-neon。

