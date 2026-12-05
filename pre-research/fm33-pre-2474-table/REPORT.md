# 票 #2474 第一步：线段划分候选的正文判例表与旧教义形式化（`fm33-pre-2474-table`）

## 一、结论汇总表（候选乘判例）

### 1.1 候选编号与定义来源

全部候选均以同一输入接口（笔序列与起点 `start = 0`）求值，并投影为统一线段摘要 `SegRow := Nat × Nat × Option SegTermKind`（即 `(起点顶点下标, 终点顶点下标, 终结方式)`）。其中 `N = some .noGap`（第一种情况确认），`F = some .secondFractal`（第二种情况确认），`O = none`（开放末段）。全部 26 组判例输入均经受检原版管线 `klineNormalize ⟨.up⟩` 与 `parsePens oldPenRule` 解析为未缩放有理数笔列，且每组均已由 Lean 内核定理证明解析出的笔数、方向与两端价位逐项吻合题设（见 `ChanTest/Table2474InputsProof.lean`）。

| 编号 | 候选名称 | Lean 定义入口 | 说明 |
|---|---|---|---|
| 1 | 现行主线 | `Chan.Defs.Base.segmentTrace .main` | 主干 `Segment.lean`（提交 `d30836a667445adfa75ea4193db4a38af032f03f`） |
| 2 | 纯分型（原始笔列解析新段） | `FM33.Table2474.segmentTracePure` | 将确认判据换为 `FM33.Absorb.breakPure`，不做并入，新段自原笔列解析（26 例上按位置取与按确认时刻取结果完全相同） |
| 3 | 首笔并入（M4a），按确认时刻取 | `FM33.Absorb.trace` | 沿用 `fm33-pre-absorb-c` 的 `ChanExplore/Absorb.lean` |
| 4 | 首笔与确认笔并入（M4b），按确认时刻取 | `FM33.Absorb.B.traceB` | 沿用 `fm33-pre-absorb-c` 的 `ChanExplore/AbsorbB.lean` |
| 5 | 只认新极值臂 | `Chan.Defs.Base.segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩` | 主干 `Segment.lean` 的 `.extremeVertex` 配置 |
| 6 | 第 81 课观察器变体 | `FM33.Lesson81.segmentTrace81 .main` | 沿用 `fm33-pre-081-check` 的 `ChanExplore/Lesson81.lean`（仅第二种情况先认分型、后查新极值） |
| 7 | 组合候选（M4b + 按确认时刻 + 81 课顺序） | `FM33.Combo.traceB81` | 现有 `Absorb.breakPure` 硬编码了先查新极值的 `observeBreakFractal`，无法直接拼装；新建 `ChanExplore/Combo.lean` 将观察器替换为 `observeBreakFractal81`（无缺口沿用纯分型，有缺口先认分型后查新极值），并与 M4b 及按确认时刻选择组合 |
| 8 | 旧教义（A 项，含 §4 G-4 缺口封闭） | `FM33.OldDoctrine.trace .doctrine` | 忠实 `.chanlun/definitions/xianduan.md` v2.6 全文（含 §4 / §10 规则 6 `strict` 缺口封闭 `closed_by_c`，对齐 `feature_seq.rs` 生产逻辑） |
| 8b | 旧教义对照臂（关闭 §4 G-4 缺口封闭） | `FM33.OldDoctrine.trace .noGapClosure` | 仅关闭 `closed_by_c`，按 §7.1 第 4 条字面仅在 a、b 间判缺口，其余与候选 8 逐行相同，用于显式隔离 G-4 影响 |

### 1.2 判例全表（26 行乘 9 列，全部单元格经 `decide +kernel` 核检）

记号：`1段` 表示 `0→11O`（第 79 课）或 `0→9O`（第 81 课、`078:52`）；`2段(3,10)` 表示 `0→3N, 3→10O`；`3段(3,8)` 表示 `0→3N, 3→8N, 8→11O`；`3段F` 表示 `0→3F, 3→6N, 6→9O`；`3段N` 表示 `0→3N, 3→6N, 6→9O`；`2段(3,6)` 表示 `0→3N, 3→6O`。括号内标注「是」或「否」表示该输出（含终结类型）是否与原文要求完全相合。

| 判例 | 原文行号与要求 | 顶点序列 | 1 现行 | 2 纯分型 | 3 M4a | 4 M4b | 5 极值臂 | 6 81变体 | 7 组合 | 8 旧教义 | 8b 旧教义无G4 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 79-上图 | `079:58,60,62`（V1+V2：3段 `0→3N,3→8N,8→11O`） | `[9,5,8,4,12,5,9,7,11,4,6,1]` | 1段（否） | 2段(3,10)（否） | 3段(3,8)（是） | 3段(3,8)（是） | 1段（否） | 1段（否） | 3段(3,8)（是） | 1段（否） | 1段（否） |
| 79-下图 | `079:58,60,64` 前半（V1+V3：2段未完成 `0→3N,3→10O`） | `[11,3,6,2,10,3,7,5,9,6,8,1]` | 1段（否） | 2段(3,10)（是*） | 3段(3,8)（否） | 2段(3,10)（是） | 1段（否） | 1段（否） | 2段(3,10)（是） | 1段（否） | 1段（否） |
| 79-下图改 | `079:64` 后半（V1+V4：9破7成3段 `0→3N,3→8N,8→11O`） | `[11,3,6,2,10,3,7,5,9,4,8,1]` | 1段（否） | 2段(3,10)（否） | 3段(3,8)（是） | 3段(3,8)（是） | 1段（否） | 1段（否） | 3段(3,8)（是） | 1段（否） | 1段（否） |
| 79-上图去并列甲 | `079:60,62`（V1+V2去并列甲：3段 `0→3N,3→8N,8→11O`） | `[9,5,8,4,12,6,9,7,11,3,6,1]` | 1段（否） | 2段(3,10)（否） | 3段(3,8)（是） | 3段(3,8)（是） | 1段（否） | 1段（否） | 3段(3,8)（是） | 1段（否） | 1段（否） |
| 79-上图去并列乙 | `079:60,62`（V1+V2去并列乙：3段 `0→3N,3→8N,8→11O`） | `[18,10,16,8,24,11,18,14,22,9,12,2]` | 1段（否） | 2段(3,10)（否） | 3段(3,8)（是） | 3段(3,8)（是） | 1段（否） | 1段（否） | 3段(3,8)（是） | 1段（否） | 1段（否） |
| 81-1a | `081:16,20,24`（图一 `5=7` 末笔过3，原图：1段 `0→9O`） | `[0,3,1,9,6,8,5,8,6,10]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 81-1b | `081:16,20,24`（图一 `5=7` 末笔平3：1段 `0→9O`） | `[0,3,1,9,6,8,5,8,6,9]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 81-1c | `081:16,20,24`（图一 `5=7` 末笔不过3：1段 `0→9O`） | `[0,3,1,10,6,8,5,8,6,9]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 81-1d | `081:16,20,24`（图一 `5<7` 末笔过3：1段 `0→9O`） | `[0,3,1,9,6,7,5,8,6,10]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 81-1e | `081:16,20,24`（图一 `5<7` 末笔平3：1段 `0→9O`） | `[0,3,1,9,6,7,5,8,6,9]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 81-1f | `081:16,20,24`（图一 `5<7` 末笔不过3：1段 `0→9O`） | `[0,3,1,10,6,7,5,8,6,9]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 81-1g | `081:16,20,24`（图一 `5>7` 末笔过3：3段第二种 `0→3F,3→6N,6→9O`） | `[0,3,1,9,6,8,5,7,6,10]` | 1段（否） | 1段（否） | 1段（否） | 1段（否） | 1段（否） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） |
| 81-1h | `081:16,20,24`（图一 `5>7` 末笔平3：3段第二种 `0→3F,3→6N,6→9O`） | `[0,3,1,9,6,8,5,7,6,9]` | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） |
| 81-1i | `081:16,20,24`（图一 `5>7` 末笔不过3：3段第二种 `0→3F,3→6N,6→9O`） | `[0,3,1,10,6,8,5,7,6,9]` | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） |
| 81-2a | `081:18,20,24`（图二 `5=7` 末笔过3，原图：1段 `0→9O`） | `[0,3,1,8,5,7,3,7,5,9]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 3段N（否） | 1段（是） |
| 81-2b | `081:18,20,24`（图二 `5=7` 末笔平3：1段 `0→9O`） | `[0,3,1,8,5,7,3,7,5,8]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 3段N（否） | 1段（是） |
| 81-2c | `081:18,20,24`（图二 `5=7` 末笔不过3：1段 `0→9O`） | `[0,3,1,9,5,7,3,7,5,8]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 3段N（否） | 1段（是） |
| 81-2d | `081:18,20,24`（图二 `5<7` 末笔过3：1段 `0→9O`） | `[0,3,1,8,5,6,3,7,5,9]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 3段N（否） | 1段（是） |
| 81-2e | `081:18,20,24`（图二 `5<7` 末笔平3：1段 `0→9O`） | `[0,3,1,8,5,6,3,7,5,8]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 3段N（否） | 1段（是） |
| 81-2f | `081:18,20,24`（图二 `5<7` 末笔不过3：1段 `0→9O`） | `[0,3,1,9,5,6,3,7,5,8]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 3段N（否） | 1段（是） |
| 81-2g | `081:18,20,24`（图二 `5>7` 末笔过3：3段第二种 `0→3F,3→6N,6→9O`） | `[0,3,1,8,5,7,3,6,5,9]` | 1段（否） | 1段（否） | 1段（否） | 1段（否） | 1段（否） | 3段F（是） | 3段F（是） | 3段N（否**） | 3段F（是） |
| 81-2h | `081:18,20,24`（图二 `5>7` 末笔平3：3段第二种 `0→3F,3→6N,6→9O`） | `[0,3,1,8,5,7,3,6,5,8]` | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段N（否**） | 3段F（是） |
| 81-2i | `081:18,20,24`（图二 `5>7` 末笔不过3：3段第二种 `0→3F,3→6N,6→9O`） | `[0,3,1,9,5,7,3,6,5,8]` | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段F（是） | 3段N（否**） | 3段F（是） |
| 078:52 | `078:52`（未成第二特征序列分型又直接新高：1段 `0→9O`） | `[0,2,1,7,5,6,3,7,5,8]` | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） | 1段（是） |
| 067:28-上 | `067:28`（第一种情况标准顶分型无缺口：2段 `0→3N,3→6O`） | `[2,7,5,9,6,8,1]` | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） |
| 067:28-下 | `067:28`（第一种情况标准底分型无缺口：2段 `0→3N,3→6O`） | `[8,3,5,1,4,2,9]` | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） | 2段(3,6)（是） |

注 `*`（候选 2 在 `79-下图`）：候选 2 不做首笔并入，在第 79 课全部五组输入上都一律输出 `0→3N, 3→10O`（第二段在 8 处恒不破坏）。因此它在 `79-下图` 上仅在端点元组层面碰巧与 `0→3N, 3→10O` 相同，在 V2（`79-上图`）和 V4（`79-下图改`）均失败，不能表达 `079:64` 所依赖的「34 与 56 合并为 36 且 9-10 被 78 包含」机制（与送审前置包将候选 2 在 V3 记为「不适用」一致）。

注 `**`（候选 8 在 `81-2g/2h/2i`）：因候选 8 启用了 `xianduan.md` §4 G-4 `strict` 缺口封闭（`closed_by_c`），在图二全部九组中，第三元素 `c = 56` 的低点 `3` 碰触第一元素 `a = 12` 的高点 `3`（相切算重合），直接把缺口降格为第一种情况（`0→3N`），不检查第二特征序列。这导致它在 `81-2a` 至 `81-2f`（原文要求 1 段）上错成 3 段；而在 `81-2g/2h/2i` 上虽端点坐标为 `0→3, 3→6, 6→9`，但将首段破坏误判为第一种情况（`.noGap`），与 `081:24` 正文「这两种情况，都属于线段破坏的第二种情况」不合。若仅按端点坐标计，候选 8 在 `81-2g/2h/2i` 上端点一致（见下表括号数字）。关闭 G-4 后的对照臂 8b 在第 81 课全部 18 组均输出正确端点与 `.secondFractal`。

### 1.3 第 79 课四个判读（V1 至 V4）汇总

| 判读 | 含义与对应行 | 1 现行 | 2 纯分型 | 3 M4a | 4 M4b | 5 极值臂 | 6 81变体 | 7 组合 | 8 旧教义 | 8b 旧教义无G4 |
|---|---|---|---|---|---|---|---|---|---|---|
| V1 | `079:60` 两图第一段止于 3 | 否 | 是 | 是 | 是 | 否 | 否 | 是 | 否 | 否 |
| V2 | `079:62` 上图（及去并列甲、乙）第二段止于 8，共三段 | 否 | 否 | 是 | 是 | 否 | 否 | 是 | 否 | 否 |
| V3 | `079:64` 下图第二段因 9-10 被 78 包含延伸至 10，未完成 | 否 | 不适用（输出同 V2/V4） | 否 | 是 | 否 | 否 | 是 | 否 | 否 |
| V4 | `079:64` 下图改（9 跌破 7）成三段 | 否 | 否 | 是 | 是 | 否 | 否 | 是 | 否 | 否 |

### 1.4 各候选相合汇总（共 26 格）

| 候选 | 精确相合数（含终结类型） | 仅端点相合数 | 不合的判例格（精确口径） |
|---|---:|---:|---|
| 1 现行主线 | 19 / 26 | 19 / 26 | 79 五组全部（上图、下图、下图改、去并列甲、去并列乙）；81-1g、81-2g（共 7 格） |
| 2 纯分型（原始笔列） | 20 / 26（去空合 V3 为 19 / 26） | 20 / 26 | 79-上图、79-下图改、79-上图去并列甲、79-上图去并列乙；81-1g、81-2g（共 6 格；另 79-下图为未并入的空合） |
| 3 首笔并入（M4a） | 23 / 26 | 23 / 26 | 79-下图（V3）；81-1g、81-2g（共 3 格） |
| 4 首笔与确认笔并入（M4b） | 24 / 26 | 24 / 26 | 81-1g、81-2g（共 2 格） |
| 5 只认新极值臂 | 19 / 26 | 19 / 26 | 79 五组全部；81-1g、81-2g（共 7 格） |
| 6 第 81 课观察器变体 | 21 / 26 | 21 / 26 | 79 五组全部（共 5 格） |
| **7 组合候选（M4b + 按确认时刻 + 81 课顺序）** | **26 / 26** | **26 / 26** | **无（0 格不合）** |
| 8 旧教义（含 §4 G-4 `strict`） | 12 / 26 | 15 / 26 | 79 五组全部；81-2a 至 81-2f（错成 3 段）；81-2g 至 81-2i（终结类型错判为第一种 `.noGap`，端点同为 3 段）（精确口径共 14 格，仅端点口径共 11 格） |
| 8b 旧教义（无 §4 G-4 缺口封闭，对照臂） | 21 / 26 | 21 / 26 | 79 五组全部（共 5 格；第 81 课 18/18 全合） |

---

## 二、旧教义条文到 Lean 对照表与所做选择

源码位置：`NEW4/ChanExplore/OldDoctrine.lean`（对照正本：提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 `.chanlun/definitions/xianduan.md` v2.6，只读参考同提交的 `rust/src/theta_v0/parser/{feature_seq.rs,second_fold.rs,segment.rs}`）。

### 2.1 条文到 Lean 对照表

| 旧教义条文 | 条文要点 | Lean 定义与分支位置（`OldDoctrine.lean`） | 忠实度核对见证（`OldDoctrineClauseChecks.lean` 与判例表） |
|---|---|---|---|
| §2（G-2）与 §10 规则 2 | 特征序列方向性包含处理（向上 `max/max`，向下 `min/min`） | `appendFeature` R3 分支（`:158-163`）与 `applySecondInclusion`（`:56-73`） | 见 81-1a 至 1f、078:52、`clause_7_1_4_gap_merge_keep_b` |
| §3（G-3）与 §10 规则 4 | 第二特征序列取与原段同向笔，任意分型（顶或底）即确认 | `evalSecondSeqAux`（`:88-101`）与 `checkSecondTail`（`:76-79`） | 见 81-1g 至 1i（底分型确认） |
| §4（G-4）与 §10 规则 6 | 缺口封闭取 `strict`（第三元素 c 与第一元素 a 重合则降格为第一种情况） | `OldDoctrineConfig.strictGapClosure`（`:10-15`）、`closedByC`（`:40-41`）、`scanTriggerLoop`（`:192-193`） | 见 81-2a 至 2i（8 与 8b 分化）与 `witness_8_8b_bare` |
| §5.1（#1344 第一问） | 第二种候选三态：`CONFIRMED`、`KILLED_BY_NEW_EXTREME`（严格越界、作废不复活）、`OPEN_AT_PREFIX_END` | `SecondTerminal`（`:25-29`）、`evalSecondSeqAux`（`:88-101`）、`scanTriggerLoop`（`:209-215`） | 见 81-1g（确认）、078:52（越界作废）、`clause_7_1_8_open_case2_blocks`（未决） |
| §5.1（#1344 第二问） | 第二种情况同笔顺序：先包含处理与分型检查，未成分型再以该笔原始极值做严格越界检查 | `evalSecondSeqAux`（`:95-100`）先 `applySecondInclusion` + `checkSecondTail`，后 `breachesExtreme`（`:82-84`） | 见 81-1g（第 9 笔同时创新高与成底分型，判 `confirmed`）与 078:52（合并后未成分型，原始新高判 `killedByNewExtreme`） |
| §6.3（#246 / #1600） | 相切口径默认 `closed`（相切算重合、不算缺口） | `hasGapAB` 严格不等（`:36-37`）、`closedByC` 闭不等（`:40-41`），与 `Segment.overlapsList` 一致 | 见 81-2a 至 2i（`c.low = 3 = a.high` 触发 `closedByC`） |
| §7.1 第 1 条 | 第一种情况候选三态：先破 b 终点即确认；先严格越过 P 作废不复活；余者落在 b 内保持未决 | `appendFeature` R1 / Tie1 / R2（`:151-156`）与 `scanTriggerLoop`（`:194-206`） | `clause_7_1_1_killed`、`clause_7_1_3_window_member`、067:28 |
| §7.1 第 2 条 | 转折点前后两元素 (a, b) 不做包含：入元素含末元素且在段方向更极端时直接追加、不合并 | `appendFeature` R1 分支 `if rightInc && moreExtreme`（`:151-152`） | `clause_7_1_2_boundary_no_inclusion` |
| §7.1 第 3 条 | 第一种情况被峰候选 b 包含的笔 `c ⊂ b` 记为窗成员、不做包含合并，b 的区间不变 | `appendFeature` R2 分支 `else if peak && (!gapAB || !leftInc)`（`:155-156`）返回原状态 `st` | `clause_7_1_3_window_member` 及第 79 课全部五组 |
| §7.1 第 4 条（先破判据与并列） | 第一种情况唯一确认判据：向上 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`（向下镜像）；P 侧并列直接由本判据裁决；有缺口并列记窗成员 | `caseOneConfirms`（`:51-53`）、`appendFeature` Tie1 分支（`:153-154`）与 R2 有缺口并列分支（`:155-156`） | `clause_7_1_4_case1_tie`、`witness_4_8_bare` |
| §7.1 第 4 条（a-b 判缺口与有缺口合并保 b） | 缺口按 `071:40` 在 a、b 间判；有缺口走 067 严格分型加第二序列；有缺口 `c ⊂ b` 按 G-2 方向性合并区间且代表笔保持 b | `hasGapAB`（`:36-37`）、`isStrictFractal`（`:45-47`）、`appendFeature` R3 中 `repIdx := if peak then last.strokeIdx else idx`（`:161`） | `clause_7_1_4_gap_merge_keep_b` |
| §7.1 第 8 条 | 同段候选按序判定，遇未决（`OPEN_AT_PREFIX_END`）第二种候选即置粘性标志封段，后续候选一律不判 | `FirstState.unresolvedBlocked`（`:114`）、`scanTriggerLoop`（`:214-215`）、`scanTrigger` 入口闸（`:221`） | `clause_7_1_8_open_case2_blocks` |
| 排除项（§7.1 第 5、6、7、9 条） | 流首段起点位移、段端门 fail-closed 诊断态、合同版本、多起点发布次序 | 不在范围内：入口直接接受外部给定 `start`，输出标准 `List (Segment P)` | 见下方选择 4 与 5 |

### 2.2 条文未说清或有内部张力处与所做选择（供独审逐条核查）

1. **选择一（最关键，直接影响第 81 课图二全部 9 格与 10,638 条折线）：G-4 缺口封闭（`strict`）与 §7.1 第 4 条的内部张力**。
   `xianduan.md` §4（G-4）与 §10 规则 6 明确将 `strict` 缺口封闭（第三元素 `c` 与第一元素 `a` 重合时把有缺口分型降格为第一种情况）定为旧教义正本，且 `feature_seq.rs:1035, 1076-1077` 生产代码也照此执行；但 §7.1 第 4 条正文写的是「缺口按 `071:40`（a、b 之间）判；有缺口则走第二种情况，仍走 067 严格分型加第二特征序列」，未重提 `closed_by_c`。本实现将主列候选 8（`OldDoctrineConfig.doctrine`）设为 `strictGapClosure := true` 以完整忠实 `xianduan.md` v2.6 全文及 `feature_seq.rs`，同时在同一定义上保留布尔配置项并增设对照臂 8b（`strictGapClosure := false`），两档同时上表并计入分歧面，不隐藏差异。实测表明：开启 `strict` 会使候选 8 在第 81 课图二 `2a` 至 `2f` 全部误判为 3 段（原文要求 1 段），并在 `2g` 至 `2i` 把破坏类型误归为第一种情况（违 `081:24`）；关闭后（8b）第 81 课 18 组全合。
2. **选择二（影响非峰处及第二序列包含合并）：动态 `dir_state` 初值、更新时机与单步不回溯**。
   `xianduan.md` §2 仅引用 `inclusion.rs` 定义方向性合并，§7.1 第 3 条提及「`dir_state` 在互含后不更新」，但正本文字未明写第一、第二特征序列的初始 `dir_state` 及合并后是否向前级联回溯。本实现严格对齐 `feature_seq.rs:567-570, 778-807` 与 `second_fold.rs:127-130, 228`：第一序列 `dirState` 初值取 `segDir`，第二序列 `dirState` 初值取 `segDir.flip`；仅在非包含追加时更新 `dirState`，互含（R1、Tie1、R2、R3）均不更新；R3 合并仅改栈顶末元素，不向前级联回溯。
3. **选择三（影响有缺口第二序列与反向笔处理）：第二序列采用任意分型且仅在同向笔处检查越界**。
   按 §3（G-3）与 `067:46`，`checkSecondTail` 同时接受顶分型与底分型（仅比较高点或低点，对齐 `Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal` 与 `second_fold.rs:266-267`）。按 `second_fold.rs:195-197`，`evalSecondSeqAux` 跳过反向笔，仅对 `p.dir = segDir` 的同向笔执行先包含分型、后严格越界。在严格交替共端笔链上，反向笔两端极值必已在相邻同向笔处出现，跳过反向笔与逐笔检查等价；若输入非共端裸笔则此选择有差异，须如实标明。
4. **选择四（第 6 条边界）：段端构造门失败时跳过触发、不发 fail-closed 诊断态；尾部补开放末段以对齐统一接口**。
   第 6 条不在范围内，且统一判例表接口要求输出 `List (Segment P)`（每个 `Segment P` 构造子本身携带三笔重叠、奇数笔、交替共端与 `078:20` 顶高于底证明）。当 `scanTrigger` 命中的 `k` 无法通过 `segmentOfPens` 时，按 `segment.rs:1145-1160` 调用 `skipTrigger k` 并继续向后扫描，不产出外部 fail-closed 诊断结构。输出方面同时提供 `confirmedSegments`（仅已确认段）与 `trace`（末尾补与 `Segment.lean` 同口径的最长合法开放段），并已在内核证毕 `confirmedSegments_eq_filter_trace`（前者恒等于后者滤去开放末段）。
5. **选择五（扫描窗口、冻结窗与同段重扫游标）：纯语义无限窗口 + `frozenFirst` 冻结窗**。
   按 §5.1 第四问与 §5.2，第二序列预算 `second_seq_scan_window` 与尾窗 `TAIL_WINDOW` 均属调度截断而非语义，故均取无限（不截断）。保留 `feature_seq.rs:552, 1063, 1096` 的 `frozenFirst` 冻结窗与 R3 合并后 `lastChecked := newStd.length - 3`（`feature_seq.rs:790`），以防止已作废的第二种候选在后续笔与 `c` 合并后改变 `closedByC` 从而复活。
6. **选择六（第一种情况开窗后的顺向笔越界）：不另在顺向笔处修改状态机准入**。
   与 `feature_seq.rs:860` 一致：在交替共端笔链上，若某顺向笔在 `b` 开窗后严格越过 `P`，其紧接的下一反向笔起于该新极值，必在 `appendFeature` 中触发 R1（或非包含追加），使 `(a, b, c)` 在 `caseOneConfirms` 中失败而作废 `b`；若该顺向笔为整串末笔，则 `b` 尚未收到第三元素本就不确认。因此仅消费反向笔的 `scanOneLoop` 在交替共端笔链上与同时观察顺向笔等价。

---

## 三、每条定理的陈述原文（共 277 条公开定理）

以下全部 277 条公开定理陈述直接逐字摘录自源码，均已通过 `lake build --wfail` 编译与 `AXIOMS.log` 公理核检，无 `sorry`、无 `native_decide`、无自定义公理。

### 旧教义结构定理（`NEW4/ChanExplore/OldDoctrine.lean`，共 1 条）

```lean
theorem confirmedSegments_eq_filter_trace (cfg : OldDoctrineConfig) (pens : List (Pen P))
    (start : Nat) :
    confirmedSegments cfg pens start =
      (trace cfg pens start).filter (fun s => s.endedBy.isSome)
```

### 26 组真实 K 线笔解析逐项核对定理（`NEW4/ChanTest/Table2474InputsProof.lean`，共 26 条）

```lean
theorem exact_q79_upper :
    (rawBarsRat (toRatList v79_upper)).length = 47 ∧
    penSummaryRat q79_upper = expectedSummaryRat .down (toRatList v79_upper)
theorem exact_q79_lower :
    (rawBarsRat (toRatList v79_lower)).length = 47 ∧
    penSummaryRat q79_lower = expectedSummaryRat .down (toRatList v79_lower)
theorem exact_q79_lower_mod :
    (rawBarsRat (toRatList v79_lower_mod)).length = 47 ∧
    penSummaryRat q79_lower_mod = expectedSummaryRat .down (toRatList v79_lower_mod)
theorem exact_q79_upper_nt1 :
    (rawBarsRat (toRatList v79_upper_nt1)).length = 47 ∧
    penSummaryRat q79_upper_nt1 = expectedSummaryRat .down (toRatList v79_upper_nt1)
theorem exact_q79_upper_nt2 :
    (rawBarsRat (toRatList v79_upper_nt2)).length = 47 ∧
    penSummaryRat q79_upper_nt2 = expectedSummaryRat .down (toRatList v79_upper_nt2)
theorem exact_q81_1a :
    (rawBarsRat (toRatList v81_1a)).length = 39 ∧
    penSummaryRat q81_1a = expectedSummaryRat .up (toRatList v81_1a)
theorem exact_q81_1b :
    (rawBarsRat (toRatList v81_1b)).length = 39 ∧
    penSummaryRat q81_1b = expectedSummaryRat .up (toRatList v81_1b)
theorem exact_q81_1c :
    (rawBarsRat (toRatList v81_1c)).length = 39 ∧
    penSummaryRat q81_1c = expectedSummaryRat .up (toRatList v81_1c)
theorem exact_q81_1d :
    (rawBarsRat (toRatList v81_1d)).length = 39 ∧
    penSummaryRat q81_1d = expectedSummaryRat .up (toRatList v81_1d)
theorem exact_q81_1e :
    (rawBarsRat (toRatList v81_1e)).length = 39 ∧
    penSummaryRat q81_1e = expectedSummaryRat .up (toRatList v81_1e)
theorem exact_q81_1f :
    (rawBarsRat (toRatList v81_1f)).length = 39 ∧
    penSummaryRat q81_1f = expectedSummaryRat .up (toRatList v81_1f)
theorem exact_q81_1g :
    (rawBarsRat (toRatList v81_1g)).length = 39 ∧
    penSummaryRat q81_1g = expectedSummaryRat .up (toRatList v81_1g)
theorem exact_q81_1h :
    (rawBarsRat (toRatList v81_1h)).length = 39 ∧
    penSummaryRat q81_1h = expectedSummaryRat .up (toRatList v81_1h)
theorem exact_q81_1i :
    (rawBarsRat (toRatList v81_1i)).length = 39 ∧
    penSummaryRat q81_1i = expectedSummaryRat .up (toRatList v81_1i)
theorem exact_q81_2a :
    (rawBarsRat (toRatList v81_2a)).length = 39 ∧
    penSummaryRat q81_2a = expectedSummaryRat .up (toRatList v81_2a)
theorem exact_q81_2b :
    (rawBarsRat (toRatList v81_2b)).length = 39 ∧
    penSummaryRat q81_2b = expectedSummaryRat .up (toRatList v81_2b)
theorem exact_q81_2c :
    (rawBarsRat (toRatList v81_2c)).length = 39 ∧
    penSummaryRat q81_2c = expectedSummaryRat .up (toRatList v81_2c)
theorem exact_q81_2d :
    (rawBarsRat (toRatList v81_2d)).length = 39 ∧
    penSummaryRat q81_2d = expectedSummaryRat .up (toRatList v81_2d)
theorem exact_q81_2e :
    (rawBarsRat (toRatList v81_2e)).length = 39 ∧
    penSummaryRat q81_2e = expectedSummaryRat .up (toRatList v81_2e)
theorem exact_q81_2f :
    (rawBarsRat (toRatList v81_2f)).length = 39 ∧
    penSummaryRat q81_2f = expectedSummaryRat .up (toRatList v81_2f)
theorem exact_q81_2g :
    (rawBarsRat (toRatList v81_2g)).length = 39 ∧
    penSummaryRat q81_2g = expectedSummaryRat .up (toRatList v81_2g)
theorem exact_q81_2h :
    (rawBarsRat (toRatList v81_2h)).length = 39 ∧
    penSummaryRat q81_2h = expectedSummaryRat .up (toRatList v81_2h)
theorem exact_q81_2i :
    (rawBarsRat (toRatList v81_2i)).length = 39 ∧
    penSummaryRat q81_2i = expectedSummaryRat .up (toRatList v81_2i)
theorem exact_q78_52 :
    (rawBarsRat (toRatList v78_52)).length = 39 ∧
    penSummaryRat q78_52 = expectedSummaryRat .up (toRatList v78_52)
theorem exact_q67_28_up :
    (rawBarsRat (toRatList v67_28_up)).length = 27 ∧
    penSummaryRat q67_28_up = expectedSummaryRat .up (toRatList v67_28_up)
theorem exact_q67_28_down :
    (rawBarsRat (toRatList v67_28_down)).length = 27 ∧
    penSummaryRat q67_28_down = expectedSummaryRat .down (toRatList v67_28_down)
```

### 第 79 课五组判例单元（45 条）与 C.1（078:58）核对定理（2 条）（`NEW4/ChanTest/Table2474Lesson79.lean`，共 47 条）

```lean
theorem cell_79_upper_c1  : runC1  q79_upper 0 = [(0, 11, none)]
theorem cell_79_upper_c2  : runC2  q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_upper_c3  : runC3  q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_c4  : runC4  q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_c5  : runC5  q79_upper 0 = [(0, 11, none)]
theorem cell_79_upper_c6  : runC6  q79_upper 0 = [(0, 11, none)]
theorem cell_79_upper_c7  : runC7  q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_c8  : runC8  q79_upper 0 = [(0, 11, none)]
theorem cell_79_upper_c8b : runC8b q79_upper 0 = [(0, 11, none)]
theorem cell_79_lower_c1  : runC1  q79_lower 0 = [(0, 11, none)]
theorem cell_79_lower_c2  : runC2  q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_lower_c3  : runC3  q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_lower_c4  : runC4  q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_lower_c5  : runC5  q79_lower 0 = [(0, 11, none)]
theorem cell_79_lower_c6  : runC6  q79_lower 0 = [(0, 11, none)]
theorem cell_79_lower_c7  : runC7  q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_lower_c8  : runC8  q79_lower 0 = [(0, 11, none)]
theorem cell_79_lower_c8b : runC8b q79_lower 0 = [(0, 11, none)]
theorem cell_79_lower_mod_c1  : runC1  q79_lower_mod 0 = [(0, 11, none)]
theorem cell_79_lower_mod_c2  : runC2  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_lower_mod_c3  : runC3  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_lower_mod_c4  : runC4  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_lower_mod_c5  : runC5  q79_lower_mod 0 = [(0, 11, none)]
theorem cell_79_lower_mod_c6  : runC6  q79_lower_mod 0 = [(0, 11, none)]
theorem cell_79_lower_mod_c7  : runC7  q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_lower_mod_c8  : runC8  q79_lower_mod 0 = [(0, 11, none)]
theorem cell_79_lower_mod_c8b : runC8b q79_lower_mod 0 = [(0, 11, none)]
theorem cell_79_upper_nt1_c1  : runC1  q79_upper_nt1 0 = [(0, 11, none)]
theorem cell_79_upper_nt1_c2  : runC2  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_upper_nt1_c3  : runC3  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_nt1_c4  : runC4  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_nt1_c5  : runC5  q79_upper_nt1 0 = [(0, 11, none)]
theorem cell_79_upper_nt1_c6  : runC6  q79_upper_nt1 0 = [(0, 11, none)]
theorem cell_79_upper_nt1_c7  : runC7  q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_nt1_c8  : runC8  q79_upper_nt1 0 = [(0, 11, none)]
theorem cell_79_upper_nt1_c8b : runC8b q79_upper_nt1 0 = [(0, 11, none)]
theorem cell_79_upper_nt2_c1  : runC1  q79_upper_nt2 0 = [(0, 11, none)]
theorem cell_79_upper_nt2_c2  : runC2  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 10, none)]
theorem cell_79_upper_nt2_c3  : runC3  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_nt2_c4  : runC4  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_nt2_c5  : runC5  q79_upper_nt2 0 = [(0, 11, none)]
theorem cell_79_upper_nt2_c6  : runC6  q79_upper_nt2 0 = [(0, 11, none)]
theorem cell_79_upper_nt2_c7  : runC7  q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]
theorem cell_79_upper_nt2_c8  : runC8  q79_upper_nt2 0 = [(0, 11, none)]
theorem cell_79_upper_nt2_c8b : runC8b q79_upper_nt2 0 = [(0, 11, none)]
theorem check_078_58_m4b_lower79 :
    inspectTrace q79_lower (FM33.Absorb.B.traceB q79_lower 0) = expectedLower79Extrema
theorem check_078_58_combo_lower79 :
    inspectTrace q79_lower (FM33.Combo.traceB81 q79_lower 0) = expectedLower79Extrema
```

### 第 81 课图一 9 组变体判例单元（81 条）（`NEW4/ChanTest/Table2474Lesson81Fig1.lean`，共 81 条）

```lean
theorem cell_81_1a_c1  : runC1  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c2  : runC2  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c3  : runC3  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c4  : runC4  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c5  : runC5  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c6  : runC6  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c7  : runC7  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c8  : runC8  q81_1a 0 = [(0, 9, none)]
theorem cell_81_1a_c8b : runC8b q81_1a 0 = [(0, 9, none)]
theorem cell_81_1b_c1  : runC1  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c2  : runC2  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c3  : runC3  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c4  : runC4  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c5  : runC5  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c6  : runC6  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c7  : runC7  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c8  : runC8  q81_1b 0 = [(0, 9, none)]
theorem cell_81_1b_c8b : runC8b q81_1b 0 = [(0, 9, none)]
theorem cell_81_1c_c1  : runC1  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c2  : runC2  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c3  : runC3  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c4  : runC4  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c5  : runC5  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c6  : runC6  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c7  : runC7  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c8  : runC8  q81_1c 0 = [(0, 9, none)]
theorem cell_81_1c_c8b : runC8b q81_1c 0 = [(0, 9, none)]
theorem cell_81_1d_c1  : runC1  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c2  : runC2  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c3  : runC3  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c4  : runC4  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c5  : runC5  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c6  : runC6  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c7  : runC7  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c8  : runC8  q81_1d 0 = [(0, 9, none)]
theorem cell_81_1d_c8b : runC8b q81_1d 0 = [(0, 9, none)]
theorem cell_81_1e_c1  : runC1  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c2  : runC2  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c3  : runC3  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c4  : runC4  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c5  : runC5  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c6  : runC6  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c7  : runC7  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c8  : runC8  q81_1e 0 = [(0, 9, none)]
theorem cell_81_1e_c8b : runC8b q81_1e 0 = [(0, 9, none)]
theorem cell_81_1f_c1  : runC1  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c2  : runC2  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c3  : runC3  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c4  : runC4  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c5  : runC5  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c6  : runC6  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c7  : runC7  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c8  : runC8  q81_1f 0 = [(0, 9, none)]
theorem cell_81_1f_c8b : runC8b q81_1f 0 = [(0, 9, none)]
theorem cell_81_1g_c1  : runC1  q81_1g 0 = [(0, 9, none)]
theorem cell_81_1g_c2  : runC2  q81_1g 0 = [(0, 9, none)]
theorem cell_81_1g_c3  : runC3  q81_1g 0 = [(0, 9, none)]
theorem cell_81_1g_c4  : runC4  q81_1g 0 = [(0, 9, none)]
theorem cell_81_1g_c5  : runC5  q81_1g 0 = [(0, 9, none)]
theorem cell_81_1g_c6  : runC6  q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1g_c7  : runC7  q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1g_c8  : runC8  q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1g_c8b : runC8b q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c1  : runC1  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c2  : runC2  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c3  : runC3  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c4  : runC4  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c5  : runC5  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c6  : runC6  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c7  : runC7  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c8  : runC8  q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1h_c8b : runC8b q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c1  : runC1  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c2  : runC2  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c3  : runC3  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c4  : runC4  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c5  : runC5  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c6  : runC6  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c7  : runC7  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c8  : runC8  q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_1i_c8b : runC8b q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
```

### 第 81 课图二 9 组变体判例单元（81 条）（`NEW4/ChanTest/Table2474Lesson81Fig2.lean`，共 81 条）

```lean
theorem cell_81_2a_c1  : runC1  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c2  : runC2  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c3  : runC3  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c4  : runC4  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c5  : runC5  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c6  : runC6  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c7  : runC7  q81_2a 0 = [(0, 9, none)]
theorem cell_81_2a_c8  : runC8  q81_2a 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2a_c8b : runC8b q81_2a 0 = [(0, 9, none)]
theorem cell_81_2b_c1  : runC1  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c2  : runC2  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c3  : runC3  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c4  : runC4  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c5  : runC5  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c6  : runC6  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c7  : runC7  q81_2b 0 = [(0, 9, none)]
theorem cell_81_2b_c8  : runC8  q81_2b 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2b_c8b : runC8b q81_2b 0 = [(0, 9, none)]
theorem cell_81_2c_c1  : runC1  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c2  : runC2  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c3  : runC3  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c4  : runC4  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c5  : runC5  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c6  : runC6  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c7  : runC7  q81_2c 0 = [(0, 9, none)]
theorem cell_81_2c_c8  : runC8  q81_2c 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2c_c8b : runC8b q81_2c 0 = [(0, 9, none)]
theorem cell_81_2d_c1  : runC1  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c2  : runC2  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c3  : runC3  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c4  : runC4  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c5  : runC5  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c6  : runC6  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c7  : runC7  q81_2d 0 = [(0, 9, none)]
theorem cell_81_2d_c8  : runC8  q81_2d 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2d_c8b : runC8b q81_2d 0 = [(0, 9, none)]
theorem cell_81_2e_c1  : runC1  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c2  : runC2  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c3  : runC3  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c4  : runC4  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c5  : runC5  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c6  : runC6  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c7  : runC7  q81_2e 0 = [(0, 9, none)]
theorem cell_81_2e_c8  : runC8  q81_2e 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2e_c8b : runC8b q81_2e 0 = [(0, 9, none)]
theorem cell_81_2f_c1  : runC1  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c2  : runC2  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c3  : runC3  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c4  : runC4  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c5  : runC5  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c6  : runC6  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c7  : runC7  q81_2f 0 = [(0, 9, none)]
theorem cell_81_2f_c8  : runC8  q81_2f 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2f_c8b : runC8b q81_2f 0 = [(0, 9, none)]
theorem cell_81_2g_c1  : runC1  q81_2g 0 = [(0, 9, none)]
theorem cell_81_2g_c2  : runC2  q81_2g 0 = [(0, 9, none)]
theorem cell_81_2g_c3  : runC3  q81_2g 0 = [(0, 9, none)]
theorem cell_81_2g_c4  : runC4  q81_2g 0 = [(0, 9, none)]
theorem cell_81_2g_c5  : runC5  q81_2g 0 = [(0, 9, none)]
theorem cell_81_2g_c6  : runC6  q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2g_c7  : runC7  q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2g_c8  : runC8  q81_2g 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2g_c8b : runC8b q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c1  : runC1  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c2  : runC2  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c3  : runC3  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c4  : runC4  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c5  : runC5  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c6  : runC6  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c7  : runC7  q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c8  : runC8  q81_2h 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2h_c8b : runC8b q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c1  : runC1  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c2  : runC2  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c3  : runC3  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c4  : runC4  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c5  : runC5  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c6  : runC6  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c7  : runC7  q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c8  : runC8  q81_2i 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]
theorem cell_81_2i_c8b : runC8b q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
```

### 078:52 与 067:28 标准形判例单元（27 条）（`NEW4/ChanTest/Table2474Core.lean`，共 27 条）

```lean
theorem cell_78_52_c1  : runC1  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c2  : runC2  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c3  : runC3  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c4  : runC4  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c5  : runC5  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c6  : runC6  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c7  : runC7  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c8  : runC8  q78_52 0 = [(0, 9, none)]
theorem cell_78_52_c8b : runC8b q78_52 0 = [(0, 9, none)]
theorem cell_67_28_up_c1  : runC1  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c2  : runC2  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c3  : runC3  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c4  : runC4  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c5  : runC5  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c6  : runC6  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c7  : runC7  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c8  : runC8  q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_up_c8b : runC8b q67_28_up 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c1  : runC1  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c2  : runC2  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c3  : runC3  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c4  : runC4  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c5  : runC5  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c6  : runC6  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c7  : runC7  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c8  : runC8  q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem cell_67_28_down_c8b : runC8b q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)]
```

### 旧教义条文逐条忠实度内核见证（6 条）（`NEW4/ChanTest/OldDoctrineClauseChecks.lean`，共 6 条）

```lean
theorem clause_7_1_1_killed :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 8, 1]) 0 = [(0, 5, none)]
theorem clause_7_1_3_window_member :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 6, 4, 5, 3]) 0 = [(0, 7, none)] ∧
    runC4 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 6, 4, 5, 3]) 0 = [(0, 3, some .noGap), (3, 8, none)]
theorem clause_7_1_2_boundary_no_inclusion :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 1, 5, 0]) 0 =
      [(0, 3, some .noGap), (3, 6, none)]
theorem clause_7_1_4_case1_tie :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 7, 1]) 0 =
      [(0, 3, some .noGap), (3, 6, none)] ∧
    runC4 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 7, 1]) 0 = [(0, 5, none)]
theorem clause_7_1_4_gap_merge_keep_b :
    runC8 (FM33.Eval.fromDir .up [0, 2, 1, 9, 5, 8, 6, 7, 4, 6, 5, 8]) 0 =
      [(0, 3, some .secondFractal), (3, 8, some .noGap), (8, 11, none)]
theorem clause_7_1_8_open_case2_blocks :
    let ps := FM33.Eval.fromDir .up [0, 2, 1, 9, 5, 7, 4, 8, 3, 6, 2]
    runC8 ps 0 = [(0, 9, none)] ∧
    runC8b ps 0 = [(0, 9, none)] ∧
    runC4 ps 0 = [(0, 7, some .noGap), (7, 10, none)] ∧
    runC7 ps 0 = [(0, 7, some .noGap), (7, 10, none)]
```

### 附带核对 C.2 最短分歧见证定理（8 条）（`NEW4/ChanTest/Div2474Witnesses.lean`，共 8 条）

```lean
theorem witness_4_7_bare :
    let ps := FM33.Eval.fromDir .up w47
    ps.length = 9 ∧ FM33.Eval.loyal w47 ps = true ∧
    runC4 ps 0 = [(0, 9, none)] ∧
    runC7 ps 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC4 ps 0 ≠ runC7 ps 0
theorem witness_4_8_bare :
    let ps := FM33.Eval.fromDir .up w48
    ps.length = 6 ∧ FM33.Eval.loyal w48 ps = true ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC4 ps 0 ≠ runC8 ps 0
theorem witness_7_8_bare :
    let ps := FM33.Eval.fromDir .up w48
    ps.length = 6 ∧ FM33.Eval.loyal w48 ps = true ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC7 ps 0 ≠ runC8 ps 0
theorem witness_4_7_8b_bare :
    let ps := FM33.Eval.fromDir .up w48
    ps.length = 6 ∧ FM33.Eval.loyal w48 ps = true ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8b ps 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem witness_8_8b_bare :
    let ps := FM33.Eval.fromDir .up w88b
    ps.length = 6 ∧ FM33.Eval.loyal w88b ps = true ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC8b ps 0 = [(0, 5, none)] ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 ≠ runC8b ps 0
theorem witness_4_7_real :
    let ps := pensOfRat (toRatList w47)
    penSummaryRat ps = expectedSummaryRat .up (toRatList w47) ∧
    runC4 ps 0 = [(0, 9, none)] ∧
    runC7 ps 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]
theorem witness_4_8_real :
    let ps := pensOfRat (toRatList w48)
    penSummaryRat ps = expectedSummaryRat .up (toRatList w48) ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC8b ps 0 = [(0, 3, some .noGap), (3, 6, none)]
theorem witness_8_8b_real :
    let ps := pensOfRat (toRatList w88b)
    penSummaryRat ps = expectedSummaryRat .up (toRatList w88b) ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC8b ps 0 = [(0, 5, none)] ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)]
```

---

## 四、附带核对的数据

### 4.1 附带核对 1（`078:58`）：第 79 课下图各段端点与段内实际高低点

输入：`q79_lower`（顶点序列 `[11, 3, 6, 2, 10, 3, 7, 5, 9, 6, 8, 1]`，经真实 K 线解析得 11 笔，笔下标 `0` 至 `10`）。核对定理为 `FM33.Table2474.Lesson79.check_078_58_m4b_lower79` 与 `check_078_58_combo_lower79`（均由 `decide +kernel` 认证）。以下只报实测数据，不下裁定。

| 候选 | 段序号 | 方向与终结态 | 覆盖原笔区间（原顶点区间） | 段起点（顶点 / 价位） | 段终点（顶点 / 价位） | 覆盖原笔实际最低点（顶点 / 价位） | 覆盖原笔实际最高点（顶点 / 价位） | 约化段 `toSeg.range` 区间 | 起点是否段内实际极值 | 终点是否段内实际极值 |
|---|---:|---|---|---|---|---|---|---|---|---|
| 4（M4b） | 第 1 段 | 向下，已确认 `.noGap` | 原笔 0 至 2（顶点 0 至 3） | 顶点 0 / `11` | 顶点 3 / `2` | 顶点 3 / `2` | 顶点 0 / `11` | `[2, 11]` | 是（`11 = 11`） | 是（`2 = 2`） |
| 4（M4b） | 第 2 段 | 向上，开放 `none` | 原笔 3 至 9（顶点 3 至 10） | 顶点 3 / `2` | 顶点 10 / `8` | 顶点 3 / `2` | 顶点 4 / `10`（另顶点 8 为 `9`） | `[2, 8]` | 是（`2 = 2`） | **否**（`8 < 10`，且 `8 < 9`） |
| 7（组合） | 第 1 段 | 向下，已确认 `.noGap` | 原笔 0 至 2（顶点 0 至 3） | 顶点 0 / `11` | 顶点 3 / `2` | 顶点 3 / `2` | 顶点 0 / `11` | `[2, 11]` | 是（`11 = 11`） | 是（`2 = 2`） |
| 7（组合） | 第 2 段 | 向上，开放 `none` | 原笔 3 至 9（顶点 3 至 10） | 顶点 3 / `2` | 顶点 10 / `8` | 顶点 3 / `2` | 顶点 4 / `10`（另顶点 8 为 `9`） | `[2, 8]` | 是（`2 = 2`） | **否**（`8 < 10`，且 `8 < 9`） |

数据要点：
1. M4b 与组合候选在第 79 课下图上输出逐段完全相同。
2. 第 2 段（向上，覆盖原顶点 3 至 10）确实出现「段的端点不是段内实际极值」：段终点为顶点 10（价位 `8`），严格低于段内实际最高点顶点 4（价位 `10`，在 M4a 首笔并入中随 `34+56→36` 被并入）及顶点 8（价位 `9`，在 M4b 确认笔并入中随 `78+9-10→7-10` 被并入）。
3. 并且，由于约化后第 2 段内部仅保留三条约化笔 `3→6`（`[2,7]`）、`6→7`（`[5,7]`）、`7→10`（`[5,8]`），调用 `Segment.toSeg.range` 得到的约化包络区间为 `[2, 8]`，与原始覆盖笔的实际区间 `[2, 10]` 不等（实际最高点 `10` 与次高点 `9` 均不在约化段笔记录中）。

### 4.2 附带核对 2（分歧面）：候选 4、7、8 两两之间（价位 0 至 5，至多 9 笔）

枚举脚本：`NEW4/ChanTest/Div2474Enum.lean`，完整日志见 `ENUM.log`。每组笔数均以独立动态规划 `totalByDP` 复核总条数，并以 `FM33.Eval.loyal` 逐条校验笔链忠实性（`invalid = 0`）。结果在首笔向上与首笔向下两个方向上完全镜像对称。

#### 4.2.1 分笔数统计（每方向 `n = 1` 至 `9` 共 `501,374` 条，其中 `n = 3` 至 `9` 共 `501,304` 条；双向合计 `1,002,748` 条）

下表列出单方向（首笔向上）计数，首笔向下与首笔向上逐格相等，双向合计恰为表中数字的两倍。单元格格式为 `完整划分 / 仅端点与确认态 / 仅已确认段`（`8b` 相关对仅列完整划分，其细目见总表）。

| 笔数 `n` | 单方向链数 | 双向链数 | (4, 7) 单向 | (4, 8) 单向 | (7, 8) 单向 | (4, 8b) 单向 | (7, 8b) 单向 | (8, 8b) 单向 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 15 | 30 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 | 0 |
| 2 | 55 | 110 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 | 0 |
| 3 | 190 | 380 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 | 0 |
| 4 | 671 | 1,342 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 | 0 |
| 5 | 2,353 | 4,706 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 | 0 |
| 6 | 8,272 | 16,544 | 0 / 0 / 0 | 328 / 328 / 328 | 328 / 328 / 328 | 308 | 308 | 20 |
| 7 | 29,056 | 58,112 | 0 / 0 / 0 | 1,380 / 1,380 / 1,380 | 1,380 / 1,380 / 1,380 | 1,296 | 1,296 | 84 |
| 8 | 102,091 | 204,182 | 0 / 0 / 0 | 8,958 / 8,958 / 8,958 | 8,958 / 8,958 / 8,958 | 7,963 | 7,963 | 995 |
| 9 | 358,671 | 717,342 | 25 / 25 / 25 | 40,854 / 40,667 / 40,854 | 40,852 / 40,647 / 40,852 | 36,657 | 36,632 | 4,220 |
| **单方向合计** | **501,374** | | **25 / 25 / 25** | **51,520 / 51,333 / 51,520** | **51,518 / 51,313 / 51,518** | **46,224** | **46,199** | **5,319** |
| **双向合计** | | **1,002,748** | **50 / 50 / 50** | **103,040 / 102,666 / 103,040** | **103,036 / 102,626 / 103,036** | **92,448** | **92,398** | **10,638** |

#### 4.2.2 各对最短分歧见证（已由 `ChanTest/Div2474Witnesses.lean` 内核定理固定，裸笔与真实 K 线双路核过）

| 候选对 | 最短笔数 | 最短见证顶点序列（首笔向上） | 前者输出 | 后者输出 | 分歧原因与内核定理 |
|---|---:|---|---|---|---|
| (4, 7) | 9 笔 | `[0, 1, 0, 3, 2, 3, 0, 2, 1, 4]` | `[(0, 9, none)]` | `[(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]` | 第 9 笔（`1→4`）同时越过顶点 3（`4 > 3`）并完成第二特征序列底分型；定理 `witness_4_7_bare`、`witness_4_7_real` |
| (4, 8) | 6 笔 | `[0, 1, 0, 2, 1, 2, 0]` | `[(0, 5, none)]` | `[(0, 3, some .noGap), (3, 6, none)]` | 第 6 笔（`2→0`）起于与顶点 3 并列的价位 `2` 并破首笔终点 `1`，旧教义按 §7.1 第 4 条先破判据确认，M4b 纯分型不认；定理 `witness_4_8_bare`、`witness_4_8_real` |
| (7, 8) | 6 笔 | `[0, 1, 0, 2, 1, 2, 0]` | `[(0, 5, none)]` | `[(0, 3, some .noGap), (3, 6, none)]` | 同上（`n ≤ 8` 时候选 4 与 7 完全重合）；定理 `witness_7_8_bare`、`witness_4_8_real` |
| (4, 8b) 与 (7, 8b) | 6 笔 | `[0, 1, 0, 2, 1, 2, 0]` | `[(0, 5, none)]` | `[(0, 3, some .noGap), (3, 6, none)]` | 同上；且注意 `46,224 - 46,199 = 25`，(4, 7) 的全部 25 条单向分歧上候选 7 与 8b 均一致；定理 `witness_4_7_8b_bare`、`witness_4_8_real` |
| (8, 8b) | 6 笔 | `[0, 1, 0, 4, 2, 3, 0]` | `[(0, 3, some .noGap), (3, 6, none)]` | `[(0, 5, none)]` | `a=[0,1]` 与 `b=[2,4]` 有缺口，`c=[0,3]` 封闭缺口，8 按 §4 G-4 降格为第一种确认，8b（及 4、7）留作第二种未决；定理 `witness_8_8b_bare`、`witness_8_8b_real` |

---

## 五、没做完或证不出的

本轮（票 #2474 第一步）要求的 A（旧教义 Lean 定义与条文对照表）、B（26 行判例全表内核求值与相合汇总）、C（`078:58` 端点极值数据核对与 4/7/8 分歧面枚举及最短见证内核固定）、D（本报告与镜像同步）全部完成，无未完成项，无证不出的单元格或见证。

按任务边界明确不在本轮范围内的后续事项如下：
1. 组合候选（候选 7）与旧教义（候选 8 / 8b）的延拓稳定性定理证明（归 #2474 下一步，本轮仅完成判例求值与分歧面）。
2. 第 71 课最后一幅图（`081:26` 提及画错者）：该图为外链图片，正本语料中缺失，无法读图上表。
3. `xianduan.md` §7.1 第 5、6、7、9 条（流首段起点位移、段端门 fail-closed 诊断态、合同版本、多起点发布次序）：题目明确排除在本轮范围外。
4. 不修改 `formal_math/Chan/Defs` 受锁声明（本轮零改动）。

---

## 六、产物清单与 sha256、`Chan/Defs` 前后摘要对比、公理日志、构建日志、镜像提交 SHA

### 6.1 `Chan/Defs` 前后摘要对比

- 开工前清单：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-table/Defs.before.sha256`（27 个文件，整文件 SHA-256：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`）
- 收工后清单：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-table/Defs.after.sha256`（27 个文件，整文件 SHA-256：`094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`）
- 逐行对比：`diff -u Defs.before.sha256 Defs.after.sha256` 退出码 0，零差异；与基线 `fm33-pre-absorb-c/Defs.original.sha256` 亦零差异。
- `Chan/Defs/Base/Segment.lean` SHA-256：`0c1a9492e54f85a6360d393f404e2bfa08d43a69a98ed11a125d2daa0576a557`（与主干提交 `d30836a667445adfa75ea4193db4a38af032f03f` 一致）。

### 6.2 构建日志、公理日志与关键词卫生

- 构建日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-table/build-wfail.log`
  命令：`./run lake build --wfail --no-ansi`（删空全部 13 个新增/复制模块的构建产物后冷编译），退出码 0，`Build completed successfully (3714 jobs).`，0 警告。
- 公理日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-table/AXIOMS.log`
  命令：`./run lake env lean ../drafts/CheckAxioms.lean`，共 277 条公开定理，全部仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集（其中 7 条仅依赖 `[propext, Quot.sound]`，270 条依赖 `[propext, Classical.choice, Quot.sound]`），0 条 `sorryAx`、0 条 `Lean.ofReduceBool`、0 条自定义公理。
- 枚举日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-table/ENUM.log`
- 关键词卫生：对全部 13 个新增/复制 Lean 文件检索 `sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque|ofReduceBool|trustCompiler`，结果 0 命中。
- 磁盘占用：`du -sh /Volumes/AgentStorage/fm/tmp/fm33-pre-2474-table` 为 93 MiB（复用只读 `.lake/packages` 符号链接加 APFS 克隆，内置盘未写入构建缓存）。

### 6.3 产物清单与 SHA-256（见 `Sources.sha256`）

```text
61badb52113759f96f6725773dc6a2e0afc70c9dd359294a8d7b29dfd1b3b530  NEW4/ChanExplore/Lesson81.lean
5670e05003e6714c6083122e5b3741c4b4dfc118aaf1aafb848b9a9426a74c71  NEW4/ChanExplore/OldDoctrine.lean
ead17ab7669310863c94cfeea96dabcb185a7a047f8b29af810d41136313ce07  NEW4/ChanExplore/Combo.lean
f4476789d8ce5a66790c7bd802bcc3c2a3fa463e5c9a0e3b4a756e76c4589d52  NEW4/ChanExplore/Candidates2474.lean
3e5db4db118ab5162586f8c8e7bf7c4e542c7d48013059da0735142f78f1836f  NEW4/ChanTest/Table2474Input.lean
42f6a7c96b51b0b990b36b6c721682fb64a88d918f5a8a1f7dceeb9c6ab7c16a  NEW4/ChanTest/Table2474InputsProof.lean
61e62493b0b668c91cf4311eb2e89ea9212e076af50b5d09f84d62ada9e97b69  NEW4/ChanTest/Table2474Lesson79.lean
0a01cce15b6335ce4f3976517889898c2588a29ed4b8eae24589cd570542df67  NEW4/ChanTest/Table2474Lesson81Fig1.lean
dfabfa3d3d2447427451613d9a02e1bcabd3cd4e7710bfec8903f536a0bf07c1  NEW4/ChanTest/Table2474Lesson81Fig2.lean
ee023cf98c6534f6a930b6e1a379993b44f67b88cba1ab703efce4cf85fa8bad  NEW4/ChanTest/Table2474Core.lean
73eb325ba8ac3811604985a4133b18a17cb453b2878a75650c1b90bdb534a232  NEW4/ChanTest/OldDoctrineClauseChecks.lean
2e2c0017554ca82d6b61e71e93bc3e17aae1a4cf51661f58fd4e21c94a121e78  NEW4/ChanTest/Div2474Enum.lean
9f55da89c527f7f5c5e335e1ddb8cf507b2b1c93477ca49941043f03a48a13a9  NEW4/ChanTest/Div2474Witnesses.lean
00b8f7ea4c1bf548003865ed0d83814e8d6a055865a90546d27cce2e499d7334  drafts/CheckAxioms.lean
93ccf41b8ae096a1298bcc8b1f5481d9a04f7e37d9288a04048d22af5f867d1e  AXIOMS.log
0097fd23b78332eb97088801ac3dccd5aab95a8e9e040c33fde15230f892d7ba  ENUM.log
1733e057710a5170db0215ef66191fb7d865891d8af74aee758891688fcd2e0a  build-wfail.log
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.before.sha256
094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7  Defs.after.sha256
```

### 6.4 镜像同步

本目录通过 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2474-table"` 同步至远端孤立分支 `wip/fm-pre-research-mirror`（`pre-research/fm33-pre-2474-table/`）。因提交哈希依赖本文件内容，实际生成的镜像提交 SHA 见收尾回报。
