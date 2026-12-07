#!/usr/bin/env python3
"""Generate updated PR #2576 body with synced line numbers, blocking-item fixes, remarks, and r1 rework summary."""
import re
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-2570-rework")
FM = ROOT / "checkout" / "formal_math"
OLD_PR = Path("/Volumes/AgentStorage/fm/work/fm-pre-verify-2576-r1/PR.md").read_text(encoding="utf-8")

# 1. Build exact declaration line map at FINAL_HEAD
loc = {}
for p in list((FM / "Chan/Proofs").glob("DirectionReaders*.lean")) + list((FM / "ChanTest").glob("Fm2555*.lean")):
    rel = str(p.relative_to(FM))
    ns = []
    for i, ln in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        m = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", ln)
        if m: ns.append(m.group(1)); continue
        m = re.match(r"^end\s+([A-Za-z0-9_.]+)", ln)
        if m and ns and ns[-1] == m.group(1): ns.pop(); continue
        m = re.match(r"^(?:private\s+)?(?:theorem|def|abbrev|structure)\s+([A-Za-z0-9_.'?]+)", ln)
        if m:
            fqn = ".".join(ns + [m.group(1)])
            loc[(rel, fqn)] = i

# Extract the three origin mapping tables from OLD_PR (lines 47..200) and update target line numbers
old_lines = OLD_PR.splitlines()
# Find section boundaries
def find_line(prefix):
    for i, l in enumerate(old_lines):
        if l.startswith(prefix):
            return i
    raise ValueError(f"Not found: {prefix}")

i_tables_start = find_line("## 逐条去向表")
i_tables_end = find_line("## 与主干已有声明的重叠对照")
table_lines = old_lines[i_tables_start:i_tables_end]

updated_table_lines = []
for ln in table_lines:
    # Fix AllAxioms.lean description (Blocking item 7, PR.md:151)
    if "`AllAxioms.lean:1-80`" in ln:
        ln = "| `AllAxioms.lean:1-80` | 脚本 | 七条 `import`、66 次公理打印及空行组成的仓外检查脚本 | 不入库 | 入库文件禁留裸 `#print axioms`；已由仓外 `check_axioms.lean` 对全部 89 条新增公开定理与 4 个 `DivFrame` 见证复核 |"
    else:
        m = re.search(r"(\|\s*`)((?:Chan/Proofs|ChanTest)/[^:`]+):(\d+)(`\s*\|\s*`)([^`]+)(`)", ln)
        if m:
            rel, fqn = m.group(2), m.group(5)
            new_ln = loc.get((rel, fqn))
            if new_ln is not None:
                ln = ln[:m.start()] + f"{m.group(1)}{rel}:{new_ln}{m.group(4)}{fqn}{m.group(6)}" + ln[m.end():]
    updated_table_lines.append(ln)

tables_block = "\n".join(updated_table_lines).rstrip()

pr_body = f"""Refs #2570

## 概述

本 PR（角色 `proof`）完成票 #2570 的第一部分：将票 #2555（方向读取：连接段与触边段读起笔、收笔还是净价方向）的研究稿五份 Lean 文件（分支 `wip/fm-pre-research-mirror` 提交 `c69c700f105b4ad04398fdc94cb7c31ca4ee0484` 的 `Research2555/{{Defs,Structure,Consistency,Reachability,Cases}}.lean`，共 59 条公开定理与见证、33 条私有引理）与独审补证文件（提交 `30a8f191f565d5b55afc3a899ac11fb5007ebbc1` 的十四份补证文件与 `inventory/baseline/` 两份基线文件，共 30 条新增公开定理与见证、4 个 `DivFrame` 见证定义、22 条私有引理，以及 7 条基线定理与 1 条匿名 `example`）整理入库至 `formal_math/`，合计新增 12 个模块、4993 行、89 条公开定理与见证（另含 4 个 `DivFrame` 见证定义）、25 条私有引理。本 PR 不改动 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、lakefile、清单或工具链文件。票 #2570 第二部分（`decl`：受锁声明文档串与台账登记）不在本 PR 范围。

入库文档串按 #2555 结论评论（https://github.com/Newchanlun/NewChanlun/issues/2555#issuecomment-7470586337 ）与独审 `AUDIT.md` 订正表口径撰写，并经第一轮核验返修校准：对 C1 至 C9 不写淘汰或唯一幸存；连接段与触边段写明原文未定、并列登记；离开段保留收笔写明为 #2320 裁定四既有裁定；研究稿三个数字化算例及 `Fm2555MatrixAndExtraWitnesses.extra_negativeCases` 反侧全假检查均写明价格、侧别与切点为构造选择、不是原文实例复算、仅作回归，且 `tower033_cn` 合法但非规范塔；56 段极性错配见证写明价表 `hPol` 与粗段端价并非同一历史，只称函数输入上的极性错配。

## 文件清单、声明数与构建性能读数

下表按平台与提交分别标注：
- OrbStack Linux 沙箱 `lake build` 耗时取自最终头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`（基线 `92813154b5a82427a9604cb2ee24a1e4dbe33925`）完整七步日志 `gate.log`（最高 16s；该 Linux 日志不含单模块 RSS；第一轮头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 上单模块最高为 17s）。
- macOS 本机独立 `lean` 耗时与 MaxRSS 取自返修提交 `67f766b0ade570bd85369203908e75318a83a669`（12 个新增文件与最终头逐字节一致）的本机 Lean 4.36.0 严格编译日志 `local_compile.log`（最高耗时 14.30s 与最高内存 1938.9 MiB 出现在不同模块；本机 macOS 内存读数不作为 Linux 峰值内存保证）。

| 主干路径 | 命名空间 | 行数（最终头） | 公开定理与见证 | 私有引理 | Linux 沙箱 `lake build` 耗时 | macOS 独立 `lean` 耗时 | macOS 独立 `lean` MaxRSS |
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
3. 候选注明未落地，主干对应与相等定理集中列在模块头，并非每一条都有独立指针（第一轮返修同时在 `DirectionReadersDefs` 的 C3 至 C7 独立候选文档串追加了指向模块头五条主干组合定理的说明）。名称检查读数如下：第一轮头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2` 上 125 项全限定名通过，作者简称驱动 120 项中 116 项通过，`exit`、`completed`、`u.dir` 需补类型或作用域，`dir_flip_inj` 在并开的命名空间中有歧义；返修后（`67f766b0ade570bd85369203908e75318a83a669` 及最终头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`）四处已分别改为 `Seg.exit`、`StageLedger.completed`、`Seg.dir`、`Chan.Proofs.DirectionReadersStructure.dir_flip_inj`，全限定名 126 项全部通过（退出码 0），简称驱动 126 项全部通过（0 失败，退出码 0）。

{tables_block}

## 与主干已有声明的重叠对照（含私有辅助引理与夹具）

以下行号对应最终头 `027f207bdb0f78ee78cba0904287a7d8a34bcb46`。

| 新增侧声明 | 主干已有声明 | 关系与处理 |
|---|---|---|
| `Chan.Proofs.DirectionReadersStructure.dir_flip_inj` | `Chan.Proofs.InterfaceLaws.dir_flip_inj` | 同题（主干为双向 `↔`，新增侧保留研究稿单向签名 `{{x y : Dir}} (h : x.flip = y.flip) : x = y`）；取主干等价式的 `.mp`，由翻转后相等推出原方向相等，不重证 |
| `Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`（私有）与 `dualCenter_zZone_hull`（私有） | `Chan.Proofs.InterfaceLaws.dual_core`、`dual_stop`、`dualBar_overlaps`、`zSegs_dual`、`zZone_dual` | `extendsWith` 由 `dual_core`、`dualBar_overlaps` 推出，`zZone_hull` 由 `zZone_dual` 取投影；其余旧辅助（`bar_eq`、`dualCenter_core`、`dualCenter_stop`、`dualCenter_zSegs`、`coreHull_eq`、`hullStep_dual`、`foldl_dualBar`）有的被间接覆盖，有的不再需要，已删去并复用主干 |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` | `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` | 不同题但局部复用：`tower_open_close_iff_odd` 证明体显式调用 `ofTowerStage_closingDir_eq` 将 `d.closingDir?` 改写为 `t.closingDir? (n + 1)` |
| `Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、`tower_seam_alternates`、私有 `altSeq_dir_period` 与公开 `dir_flip_flip` | `ChanTest.Fm10bParity.O1`、`O2` 及私有 `dir_period`、`flip_flip` | 不同题：`O1` 刻画单个 `CutRow` 非末块奇偶与上层起笔交替的等价，`O2` 为底层奇长切片首末同向单向蕴含；本组定理将底层两端绑定到经塔提取的正深度 `Decomposition` 与 `closingDir?` 并覆盖末块及跨块收起接缝。`altSeq_dir_period` 为私有，`dir_flip_flip` 为公开，与测试道私有 `dir_period`、`flip_flip` 同题异名（证明道不导入测试道，保留） |
| `Chan.Proofs.DirectionReadersStructure.mapM_coarsen_len_get`（私有，`:793`，原 r1 `:791`）及 `stage_ascend_dir_aligned`（`:821,:853`，原 r1 `:819,:851`） | `Chan.Proofs.RealEndpoints` 私有粗化引理（`:247`）及层对齐与首端点定理 | 私有粗化引理同题；`stage_ascend_dir_aligned` 直接复用 `RealEndpoints` 的层对齐与首端点定理 |
| `Chan.Proofs.DirectionReadersReachability.win_start_stop`（私有，`:349`，原 r1 `:348`） | `Chan.Proofs.Fm10bExpandBranch` 私有窗口结果（`:471`）及 `Chan.Proofs.CanonicalTower.win_fields` | 与 `Fm10bExpandBranch:471` 的私有窗口结果重叠，其中覆盖与上界两项也见 `Chan.Proofs.CanonicalTower.win_fields` |
| `ChanTest.Fm2555StructureWitnesses.mkSegInt`（`:140`）、`segsOfPathInt`（`:148`） | `ChanTest.Closeout2320Witnesses.mkStepSeg` 及主干造路径夹具 | `mkSegInt` 与 `Closeout2320Witnesses.mkStepSeg` 定义相同，`segsOfPathInt` 与主干造路径夹具同构 |
| `Chan.Proofs.DirectionReadersDefs.oscillationPointWith`、`firstPointWith` | `ChanTest.Closeout2320Witnesses.oscillationWithDir`、`firstPointWithConnectorDir` | 主干测试道的 `oscillationWithDir` 与 `firstPointWithConnectorDir` 分别是新接口固定整数价格、读取器，后者再固定离开收笔的特例 |
| `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs` | `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`、`oscillationTower_canonical_valid` | 同源 10 段路径与规则、陈述不同：主干以局部 `oscillationWithDir` 陈述，新增条对接 #2555 参数化读取器接口并显式断言 `length = 10`（配对 10 段下界）且供矩阵见证 `probe_osc_grids`、`extra_sellAbsent` 使用，保留并在文档串注明重叠 |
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

以下为第一轮提交头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2`（原基线 `acd29594bf85431ada5fe198b5e261c01bff5556`）的七步闸门历史记录（最终头追平主干后的七步读数见文末「第一轮核验与返修」一节）：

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

逐条公理检查（仓外驱动 `check_axioms.lean`，覆盖全部 89 条新增公开定理与见证及 4 个 `DivFrame` 见证定义，共 93 项，退出码 0；返修后在 `67f766b0ade570bd85369203908e75318a83a669` 复跑结果相同）：

- 89 条新增公开定理与见证：零依赖 2 条（`dir_flip_flip`、`dir_flip_inj`）；仅 `[propext]` 1 条（`depth0_close_eq_open`）；`[propext, Quot.sound]` 54 条；`[propext, Classical.choice, Quot.sound]` 32 条。
- 4 个 `DivFrame` 见证定义（`P33.frame_t`、`P49.frame_t`、`JoinedFrame.frame_t`、`JoinedFrame.frame_f`）：均为 `[propext, Classical.choice, Quot.sound]`。
- 零 `sorry`、零 `native_decide`、零自定义公理、零禁用词；返修后 126 项全限定声明名与 126 项简称检查均退出 0（0 失败）。

## 未做与未核实事项

- 本头不含 #2570 的 `decl` 改动。
- 深度至少 2 的逐规则可达性、深度 1 各规则最短长度及任意 `atDepth` 与子规则组合未穷举；严格共端同源情形的 C8/C9 分离、56 段同源帧及生产 Rust 读法未核实。正深度塔定理、任意深度 `noCap` 与 F2 第二层见证已入库。

## 第一轮核验与返修

第一轮非作者核验在头 `e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2`（原基线 `acd29594bf85431ada5fe198b5e261c01bff5556`）上裁定 `BLOCK`：89 条公开定理与见证及 4 个 `DivFrame` 定义陈述保真、七步全绿，阻塞来自十处文档串与 PR 正文表述及三条备注，无需改动任何定理陈述或证明。

### 十项阻塞项与三条备注修订记录

下列行号括注「原 r1 -> 现行」，均只改文档串、模块头或 PR 正文：

1. **阻塞项 1（充分条件误写为必要条件）**：`DirectionReadersDefs.lean` 原 r1 `:26,:35,:39,:47,:116,:191,:230,:237,:275`（现行 `:26-27,:35-36,:40-41,:48,:122-123,:197,:236-237,:243-244,:281-282`），去除全部「仅当」「仅在」，改为说明取所列读取器组合时与主干逐点相等（活性假设为逻辑等价），五条定理给出充分条件、不主张唯一性，并保留各处原有参数与定理链接。
2. **阻塞项 2（接口与镜像前提写宽）**：`DirectionReadersDefs.lean` 原 r1 `:64`（现行 `:65`）改为说明接口返回 `Option Dir`，具体读取器决定何时返回 `none`，类型本身不约束界外读数；原 r1 `:134-136`（现行 `:140-142`）改为说明 C8 保留选定的离开读取器、不要求连接段方向、只要求窗内有实段通过力度判定，离开取收笔时相对主干只去掉连接方向门。`DirectionReadersStructure.lean` 原 r1 `:18-21`（现行 `:18-22`）改为分项写明震荡点、参数化一类点、C8、C9 的读取器等变条件、`P : Type` 限定及三类一类点判定对两侧力度在对应分解、对偶中枢和相同下标上相等的要求。
3. **阻塞项 3（平端见证写成普遍触发条件）**：`Fm2555StructureWitnesses.lean` 原 r1 `:31-32`（现行 `:31-32`）改为仅在具体深度 0 分解 `d0FlatDecomp` 上陈述买侧切点 3 的真假结果。
4. **阻塞项 4（反侧回归缺票面限定）**：`Fm2555MatrixAndExtraWitnesses.lean` 原 r1 `:17-19,:96-97`（现行 `:18-19,:97-98`）补明三组价格、侧别与切点是构造选择，不是原文实例复算，仅作回归，反侧分别 7、7、8 项全假，033 的塔合法但非规范；PR 正文概述同步校准。
5. **阻塞项 5（成核位置与分类结果分情形）**：`DirectionReadersReachability.lean` 原 r1 `:28-32,:523-525`（现行 `:28-32,:523-526`）改为写明若最早种子始于 `s` 则完成块终止于 `s + 3`，并对 `noCapRule` 区分零枢 `none`、单枢 `some .consolidation`、至少两枢时首对外缘不严格分离且分类为 `none`，三种情况都不是目标趋势。
6. **阻塞项 6（信号真值与读取器分开、不把定理外计算归给定理）**：`Fm2555CouplingWitnesses.lean` 原 r1 `:201-204`（现行 `:203-204`）改为按一买判定表述真假；`Fm2555TrendReachabilityWitnesses.lean` 原 r1 `:15-18`（现行 `:16-18`）改为写明第 1、2 组及 `cleanSplitRule` 的起笔、收笔、净价一买真假，另列第 1 组及 `cleanSplitRule` 的 C8 真，并写明 `P33.verified_t` 针对默认第 1 组。
7. **阻塞项 7（PR 名称检查、文档串与 `AllAxioms` 表述）**：已在 PR 正文订正 `IsDualDecomp` / `ReaderMirrorEquiv` / `readerVector` / `agreementRow` / `RowMin` 分类、候选指针范围、首轮与返修名称检查读数及 `AllAxioms.lean` 内容；并在 `DirectionReadersDefs.lean` 现行 `:78-108`（C3 至 C7 独立候选文档串）追加指向模块头五条主干组合定理的说明。四个简称失败处（`DirectionReadersDefs.lean` 原 `:322` -> 现 `:328` `exit`、`DirectionReadersReachability.lean:68` `completed`、`DirectionReadersReachability.lean` 原 `:755` -> 现 `:756` `u.dir`、`DirectionReadersStructure.lean` 原 `:92` -> 现 `:93` 歧义 `dir_flip_inj`）分别改为 `Seg.exit`（并同步改 `Seg.entry`）、`StageLedger.completed`、`Seg.dir`、`Chan.Proofs.DirectionReadersStructure.dir_flip_inj`，重跑全限定名 126 项与简称 126 项检查均为 0 失败（退出码 0）。
8. **阻塞项 8（主干重叠对照）**：`DirectionReadersStructure.lean` 原 r1 `:88-94`（现行 `:90-95`）改为写明公开 `dir_flip_flip` 与测试道私有 `flip_flip` 同题异名，`dir_flip_inj` 取主干等价式的 `.mp`；PR 正文重叠对照表补全 `extendsWith` / `zZone_hull`、私有与公开区分、`RealEndpoints` 粗化引理与层对齐复用、`Fm10bExpandBranch` 与 `CanonicalTower.win_fields` 窗口重叠、`Closeout2320Witnesses.mkStepSeg` / 造路径夹具及 `oscillationWithDir` / `firstPointWithConnectorDir` 特例关系。
9. **阻塞项 9（适配改动清单与来源纠偏）**：已在 PR 正文「全部适配改动清单」补全 `Probe.lean:30` `tj`、`mkFPDecomp9` 推广与归并、各类夹具与诊断辅助改名/归并/移出、节变量与资源选项适配及 `min_base_len_oscillation_nine` 仅改所调下界引理名，并明列保留的 25 条私有引理。
10. **阻塞项 10（未核实边界）**：已在 PR 正文「未做与未核实事项」按核验口径改写。
11. **三条备注**：
    - 备注 1：`DirectionReadersReachability.lean` 原 r1 `:42,:755`（现行 `:42,:756`）将「即收笔方向」改为「此处指这四个输入段中末段的方向」；`DirectionReadersCoupling.lean` 原 r1 `:17-18`（现行 `:17-18`）写明「索引式要求后继存在，切点式另有 `0 < cut < d.steps.length`」。
    - 备注 2：PR 正文性能表按 Linux 与 macOS 平台及提交号分栏标注，并注明 Linux 日志无单模块 RSS、macOS 内存不作为 Linux 峰值内存保证。
    - 备注 3：在 `Fm2555StructureWitnesses.lean`（`:166-167,:225-226`）、`Fm2555TrendReachabilityWitnesses.lean`（`:74-75,:183-184`）、`Fm2555CouplingWitnesses.lean`（`:147-148,:248-249`）、`Fm2555BridgeFramesWitnesses.lean`（`:69-70,:172-173`）、`Fm2555JoinedFrameWitnesses.lean`（`:67-68`）的 `mkOsc` 与 `mkFP` 夹具文档串统一注明仅构造分解、本身不保证 `ValidDecomp` 或 `IsCanonical`。

### 全量文档串自查另改行

在 12 个新增文件的全部模块头与文档串中逐一排查限定词及定理外数字/真值声称，另改以下行（现行行号）：

- `DirectionReadersDefs.lean:42,358`：`c9_implies_c8` 说明补充 `P : Type` 限定，将「合法分解」收紧为「分解」以避免与 `ValidDecomp` 混淆。
- `DirectionReadersStructure.lean:39,381-382,452-453,524,545-546,741`：模块头「相邻两段」收紧为「相邻两有效段」；`firstPointWith_mirror`、`firstPointNoConnDir_mirror`、`c9_mirror` 文档串补齐「两侧力度在对应分解、对偶中枢和相同下标上相等」前提；`net_mirror` 与 `c9_mirror` 补齐 `P : Type` 限定；`agreement_exactRow` 区分定理自身 `a ≠ b` 条件与经塔提取偶数块背景。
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
- 追平主干基线：`92813154b5a82427a9604cb2ee24a1e4dbe33925`（合并提交，未变基）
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

作者模型：gemini-4-neon。
"""

# Sanity checks: no em-dash / en-dash, ends with required author line
for bad in ("——", "—", "–"):
    assert bad not in pr_body, f"Found forbidden dash {bad!r} in PR body!"
assert pr_body.rstrip().endswith("作者模型：gemini-4-neon。")

out = ROOT / "logs" / "PR_BODY_v2.md"
out.write_text(pr_body, encoding="utf-8")
print(f"Wrote {out} ({len(pr_body)} chars, {len(pr_body.splitlines())} lines)")
