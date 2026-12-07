Refs #2558

本 PR 完成票 #2558 第二、三步中属于 `decl` 角色的工作：在新模块 `formal_math/Chan/Audit/Literal/MainlinePen.lean` 补齐 #2321 裁定 `R-7` 要求归档的两条笔的字面命题，处理 #2558 评论登记的四条字面层观察，更新七组否证台账与 B-7 登记，重算 `formal_math/statement-lock.json` 并刷新 `.github/devskim-reviewed-1488.json`。不改 `Chan/Audit/Math/`、`Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proofs/`、`ChanTest/`、`formal_math/verification/`、`rust/` 及旧目录 `formal/`。

## 一、新增两条笔的字面命题（归入 B-7）

两条新命题写入独立模块 `formal_math/Chan/Audit/Literal/MainlinePen.lean`（该模块 `public import Chan.Defs.Base.Pen`，满足 `Chan.Audit.Literal` 导入 `Chan.Defs` 的车道规则，且 `Chan.Defs.Base.Pen` 为已锁定模块）。`PenAndSegment.lean` 不导入主线模块，文件头与模块说明同主干。

**登记组别及理由**：归入 **B-7**（而非 B-42）。B-7 承载笔规则及其边界现象（#2321 裁定的 `R-1`、`R-2`、`R-3`、`R-4`、`R-9` 均已登记在 B-7，且 B-7 原引文表已有 `077:40`），同时其 `target_audit_status` 为「已分离」、`audit_status` 保持为空；B-42 专管关键笔误与逻辑方向写反，且本 PR 将 B-42 的实际审核状态改为「已否证」，而这两条新命题并非笔误，且其否定定理待下一个 `audit` PR 入库，因此归入 B-7 并采用 `b7_` 前缀。B-7 的 `citations` 同步补入 `091:28`（`admit_id: 1364`），`literal_lean_defs` 补入两条新声明。

### 1. `Chan.Audit.Literal.b7_penDecompUniqueLiteral`（`077:40`）

```lean
def b7_penDecompUniqueLiteral : Prop :=
  ∀ (r : Chan.Defs.Base.PenRule)
    (bars : List (Chan.Defs.Base.MergedBar Int))
    (xs ys : List (Chan.Defs.Base.LocalFractal Int)),
    Chan.Defs.Base.IsInclusionFree bars →
    Chan.Defs.Base.ValidPenDecomp r bars xs →
    Chan.Defs.Base.ValidPenDecomp r bars ys →
    xs = ys
```

- **引文课行**：`docs/chanlun/text/blog/077-第77课.md:40`（位于 `---------↑正文---------` 第 92 行之前，行首无注记，行内无注）。
- **声明所摘连续引文**：「因此，在确定笔的过程中，必须要满足上面的条件，这样可以唯一确定出笔的划分。」
- **正本整行原文**：`因此，在确定笔的过程中，必须要满足上面的条件，这样可以唯一确定出笔的划分。这个划分的唯一性很容易证明，假设有两个都满足条件的划分，这两个划分要有所不同，必然是两个划分从第N-1笔以前都是相同的，从第N笔开始出现第一个不同，这个的N可以等于1，这样就是从一开始就不同。那么第N-1笔结束的位置的分型，显然对于两个划分的性质是一样的，都是顶或底。对于是顶的情况，那么第N笔，其底对于两个划分必然对应不同的底分型，否则这笔对两个划分就是相同的，这显然矛盾。由于分型的划分是唯一的，因此，这两种不同的划分里在第N笔对应的底分型，在顺序上必然有前后高低之分，而且在这两个底之间不可能还存在一个顶，否则这里就不是一笔了。`
- **关于前提**：原文字面未附加相邻局部分型两两成笔的充分前提（#2560 仓外证出的条件结论依赖该附加前提）；按原文字面在无包含合并 K 线列上对主干 `ValidPenDecomp` 形式化后，该命题为假。

### 2. `Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`（`091:28`）

```lean
def b7_penOnlineStateAlwaysSomeLiteral : Prop :=
  ∀ (r : Chan.Defs.Base.PenRule)
    (bars : List (Chan.Defs.Base.MergedBar Int))
    (tie : Chan.Defs.Base.PenTiePolicy),
    Chan.Defs.Base.IsInclusionFree bars →
    bars ≠ [] →
    ∃ s, Chan.Defs.Base.penOnlineState r bars tie = some s
```

- **引文课行**：`docs/chanlun/text/blog/091-第91课.md:28`（位于 `---------↑正文---------` 第 62 行之前，行首无注记；行尾嵌有非作者注「（娇：第二条分1最后确认成笔，2最后确认不成笔）」，摘引按四步核对避开该行内注，与准入表 `admit_id: 1364` 的 `author_spans: [[0, 102]]` 一致）。
- **声明所摘连续引文**：「缠中说禅笔定理：任何的当下，在任何时间周期的K线图中，走势必然落在一确定的具有明确方向的笔当中（向上笔或向下笔），而在笔当中的位置，必然只有两种情况：一、在分型构造中。二、分型构造确认后延伸为笔的过程中。」
- **正本整行原文**：`缠中说禅笔定理：任何的当下，在任何时间周期的K线图中，走势必然落在一确定的具有明确方向的笔当中（向上笔或向下笔），而在笔当中的位置，必然只有两种情况：一、在分型构造中。二、分型构造确认后延伸为笔的过程中。（娇：第二条分1最后确认成笔，2最后确认不成笔）`

### 3. 仓外否定证明核验结果

两条新命题的否定证明不进本 PR，原件保存在 `wip/fm-pre-research-mirror` 供下一个 `audit` PR 入库（Lean 4.36.0，零 `sorry`、零 `native_decide`、零自定义公理）。表中两个原件在作者提交 `bc4648a3` 上编译通过。模块拆分之后（提交 `1734b707` 起）两原件直接编译均退出 1，首错是导入路径；各自仅将第 3 行替换为 `public import Chan.Audit.Literal.MainlinePen` 后均退出 0，证明体及表中公理依赖不变（第一轮非作者核验实测）：

| 文件（镜像路径） | SHA-256 | 核验内容与公理 |
|---|---|---|
| `pre-research/fm-pre-2558-decl/refute_b7_penDecompUniqueLiteral.lean` | `22b77023825d6094559e2866e057cc26b7eacc25363039520f3dc7c60ab07e58` | 在主干 `oldPenRule` 上分别以 #2321 见证 `W7c`（首端不同）与 `F6`（同首端）证出两条不相等且满足 `ValidPenDecomp` 的分解，各自推出 `¬ b7_penDecompUniqueLiteral`；两者均由 `klineNormalize` 产出且满足 `IsInclusionFree`；公理仅 `[propext]`（`W7c`）与 `[propext, Quot.sound]`（`F6`） |
| `pre-research/fm-pre-2558-decl/refute_b7_penOnlineStateAlwaysSomeLiteral.lean` | `ee54f65cfc2fea90c2933ac16c3c0dc2d3308659f67882fa026415f4525d2487` | 以 #2321 见证 `W8a`（非空且 `IsInclusionFree` 的两根上升合并 K 线）证出 `penOnlineState oldPenRule exW8a .preferEarlier = none`，推出 `¬ b7_penOnlineStateAlwaysSomeLiteral`；另以 `W8c` 证出 `some ⟨.up, .extending⟩` 确认结论非恒假；公理仅 `[propext]` |

## 二、四条字面层观察的处理

仅补充文档串，不改任何已有声明的名称、陈述、定义体或原有引文块：

1. **B-2 `b2_reply019NoBoundaryOnlyOverlapLiteral`**（`formal_math/Chan/Audit/Literal/OrderAndCenter.lean`）：原有文档串未说明公式比名字更强，已补写说明公式要求每一组相连交替三段都有正宽公共交（`b2_tripleStrictOverlap`），比命题名字面的不能仅触边更强（公式同时排除无交集与单点触边）。
2. **B-23 `b23_validPostCompletedDownTrendTrace`**（`formal_math/Chan/Audit/Literal/SignalsAndLevels.lean`）：原有文档串未显式排除后续下跌已完成与终止条件，已补写说明本类型记录先前完成的向上走势 `t1` 及其后的下跌链，不含后续下跌已经完成的前提，也没有价格下界或强制终止的条件。
3. **B-36 `b36_closedPostStandFailureTrace` 与 `b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`**（`formal_math/Chan/Audit/Literal/PenAndSegment.lean`）：两处文档串明确：确认段至少一根，且至少一根的低点严格高于上边沿；项目没有另设多根持续确认的门槛。
4. **B-38 `b38_validSameLevelDecompChain`**（`formal_math/Chan/Audit/Literal/OrderAndCenter.lean`）：原有文档串仅有标题句，已补写说明本前提允许空桥（`bridgeSegs = []`）与两枢价格区间重叠，不要求先以第三类点破坏前枢，与字面破坏链（`b38_validLiteralDestructionChain`）及严格无缺口破坏链（`b38_validStrictDestructionChain`）是不同的前提。

## 三、台账改动摘要（`formalization.yaml` 与 `HISTORY.md`）

- 11 条否定定理与 2 条补充见证的全限定名已逐条以 `#check` 在 Lean 4.36.0 下核实存在于 `Chan.Audit.Math.LiteralRefutations`。
- 7 组（B-2、B-3、B-9、B-23、B-36、B-38、B-42）的 `audit_status` 由 `null` 改为 `"已否证"`；其余 39 组及这 7 组的其他状态字段（`disposition`、`delivery_state`、`target_audit_status`）均与基线一致。B-17 未改动。
- 这 7 组的 `history_revision` 与 `HISTORY.md` 对应条目均非空，在末尾同步追加 PR #2561 入库的否定定理全限定名与适用范围（措辞严格对齐 `LiteralRefutations.lean` 模块头，不扩大范围，不写原文错了）：
  - **B-2**：登记 `refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`、`refute_b2_reply019NoBoundaryOnlyOverlapLiteral`、`refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`；三靶分别立证，不否定 `b2_upTripleNoBreakPriorLow` 加强条件后的重合结论。
  - **B-3**：登记 `refute_b3_literalThirdDisjointFromOscillation`；限定于同位置含等号字面第三类买卖点与触及即震荡互斥断言，不涉及主线严格不触核口径。
  - **B-9**：登记 `refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`、`refute_b9_standardizedAlwaysConnectedLiteral`；限定于独立标准化后的折线连通断言，不是主线 `.main` 分段断链。
  - **B-23**：登记 `refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`；限定于不带活性前提的无条件命题。
  - **B-36**：登记 `refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` 与补充见证 `b36_longWitness_no_top_fractal`；只针对项目的确认条件，第 108 课正文第 18 行的「有效站住分型区间上边沿」没有规定这一确认条件。
  - **B-38**：登记 `refute_b38_centerTheorem2ExhaustiveLiteral`、`refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` 与补充见证 `b38_sameLevelDistinct_no_branch`；严格无缺口破坏的正向边界命题 `b38_centerTheorem2ExhaustiveStrictGaplessBoundary` 不在否定之列。
  - **B-42**：登记 `refute_b42_penProofCasesPartitionLiteral`；不替同条其他勘误作证。
- **B-7**：在 `citations` 补入 `091:28`（`admit_id: 1364`），在 `literal_lean_defs` 补入两条新命题名，在 `history_revision` 与 `HISTORY.md` 补记两条新命题及其出处（#2321 的 `R-7` 与 #2558）与待后续 `audit` PR 入库。
- `formalization.yaml` 解析为 46 条；35 条非空 `history_revision` 与 `HISTORY.md` 去掉反引号和加粗标记后逐条一致。

## 四、语句锁差异（`formal_math/statement-lock.json`）

总条数由 3562 增至 3564（差异仅新增 2 行，0 改动，0 删除）：

```diff
+  "Chan.Audit.Literal.b7_penDecompUniqueLiteral": "630b8d5ddad1f25de0f75e9490a90eb9cc2afe8fda80524e36428857fa112db4",
+  "Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral": "d55de8b10d66ccff277835caf47c7de54bc03cda8c26223874d7c7f5f28d99d7",
```

## 五、本地验证结果

### 1. 七步闸门（`run.py`，角色 `decl`，基线 `7839cd90b09f9342f091d49d69c942c249323b8e`，头提交 `bc4648a3b8417a684eaa35c8b20e54c47a44a088`）

总退出码 `0`，末行 `FM RESULT GREEN 七步全绿`：

- 第 1 步 `precheck`：GREEN（0.5s，`role=decl`）
- 第 2 步 `fetch`：GREEN（4.6s，受信 840 个文件，内容 83 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
- 第 3 步 `auditor`：GREEN（4.7s，`fm_audit` sha256 `f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
- 第 4 步 `headers`：GREEN（0.1s，83 个文件头）
- 第 5 步 `shape`：GREEN（108.9s，83 个文件分 23 组库导入，2849 条命令，115 个派生目标类节点；传递闭包 3423 个模块含工具链；1759 个外部模块通过 Lake 只读缓存核验）
- 第 6 步 `build`：GREEN（48.0s，83 个模块都有产物，`.lake` 全部目录项合乎形状表）
- 第 7 步 `env`：GREEN（6.4s，83 个模块，3564 条锁行）

### 2. 引文与台账脚本核对

- `formalization.yaml` 解析 46 条；仅 7 组 `audit_status` 由空变为 `"已否证"`，其余状态字段与基线逐组一致；35 条 `history_revision` 与 `HISTORY.md` 去标记后逐条一致。
- `formalization.yaml` 的 380 条 `quote` 均为博文正本对应行的连续子串（0 失败）。
- 五个字面模块（原四个加 `MainlinePen.lean`）共 296 条带课行号的指定引文，全部是博文正本对应行的连续子串（0 失败）。
- 台账与文档串叙述里带课行号、放引号内的文字共扫出 34 条，其中本 PR 新增的 2 条（B-36 提及第 108 课正文第 18 行的「有效站住分型区间上边沿」）均命中正本连续原话（基线原有 1 条为 B-38 `exact_proposition` 的 `093:30` 省略号示意，未改动）。

### 3. DevSkim 扫描与审查文件刷新

- 以本机缓存镜像 `devskim-scanner:1.0.90` 扫描：作者在拆分前扫的是当时修改的 6 个源文件；第一轮核验在拆分后的头上扫了全部八个变更文件，仅 `formal_math/statement-lock.json` 命中 3564 条（`DS173237` 3563 条、`DS117838` 1 条），其余七个文件为零。
- 仅刷新 `.github/devskim-reviewed-1488.json` 中 `formal_math/statement-lock.json` 一项的 `sha256_bytes` 与 3564 条结果身份，其余条目逐字节未动，保持单行紧凑 JSON。
- `scripts/devskim_reviewed_false_positives.py` 读数：`{"keys": [], "excluded_results": 3564, "remaining_results": 0}`；`scripts/devskim_sarif_gate.sh` 退出码 `0`（相对 `.github/devskim-baseline.json` 零新增发现）。

## 六、未做事项（留给下一个 `audit` 角色的 PR）

- 将两条新命题 `b7_penDecompUniqueLiteral` 与 `b7_penOnlineStateAlwaysSomeLiteral` 的否定定理入库至 `formal_math/Chan/Audit/Math/`：后续 `audit` PR 按上述方式更新导入，再将两条否定定理入库。
- 订正 `formal_math/Chan/Audit/Math/LiteralRefutations.lean` 中两条补充见证（`b36_longWitness_no_top_fractal`、`b38_sameLevelDistinct_no_branch`）文档串里「否定对象仍是……的前提与结论」一处措辞（属 `audit` 角色路径，本 PR 不触碰 `Chan/Audit/Math/`）。

## 主控补记（Claude Fable 5.2）

- 模块拆分：作者原稿把两条新命题放进 `PenAndSegment.lean` 并给该文件加了 `public import Chan.Defs.Base.Pen`。字面层原有四个模块都不导入主线模块；这两条命题的陈述引用主干声明，与其余字面定义性质不同。主控把它们连同文档串原样移到 `Chan/Audit/Literal/MainlinePen.lean`（提交 `1734b707339e363b973e74fefc54b77cd6653772`），`PenAndSegment.lean` 的文件头恢复为主干原样。声明名、陈述与 `statement-lock.json` 不变；台账 B-7 的 `target_modules` 加了新模块，B-7 修订句里的文件名同步，`history_revision` 与 `HISTORY.md` 35 条逐条一致。
- 追平主干：PR #2563 合入后，主控把主干 `ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb` 合并进本分支，无冲突。
- 上文「验证结果」一节的七步读数、头提交与模块数（83）对应作者提交 `bc4648a3b8417a684eaa35c8b20e54c47a44a088`，在拆分与追平之前。
- 第一轮非作者核验（`gpt-6.2-astra`）在 `1734b707339e363b973e74fefc54b77cd6653772` 上给出 `BLOCK`：七步闸门全绿（95 个模块，3564 条锁行，声明锁新增 2 项、修改 0 项、删除 0 项），两条 B-7 字面命题符合 `R-7`，引文过四步核验，七组台账与 35 条修订句对账通过，DevSkim 基线外新增 0；阻塞项是三处文字（仓外证明的导入路径在拆分后失效而正文未说明、B-36 的确认段下限写错、正文文件计数是拆分前的口径）。记录在分支 `wip/fm-pre-research-mirror` 提交 `cf2566a7c7c6da108695570104dd7e7797f2f97c` 的 `pre-research/fm-pre-verify-2569-r1/核验.md`。
- 返修（主控，提交 `8fb88cddd721970df563cc3c200414d2ebe35174`）：B-36 两处文档串改为「确认段至少一根，且至少一根的低点严格高于上边沿；项目没有另设多根持续确认的门槛」；B-7 修订句末改为「本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空」（`formalization.yaml` 与 `HISTORY.md` 同句）；正文三处按核验给的文字订正。
- 现头 `8fb88cddd721970df563cc3c200414d2ebe35174`，基线 `ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb`，`git patch-id --stable` 为 `0d775a5a56a8c458ab76ecfcf2503812beee6268`，改动 8 个文件。现头的七步闸门由第二轮非作者核验重跑。

作者模型：gemini-4-neon（模块拆分、返修提交与本节由主控 Claude Fable 5.2 所作）。

