Refs #2558

本 PR 完成票 #2558 中 `audit` 角色的两项收尾内容：将两条依赖主干笔定义的 B-7 字面命题否定定理入库至新模块 `formal_math/Chan/Audit/Math/MainlinePenRefutations.lean`，并订正 `formal_math/Chan/Audit/Math/LiteralRefutations.lean` 中两条补充见证文档串的措辞。

## 模块放置与导入道依据

- 新增路径：`formal_math/Chan/Audit/Math/MainlinePenRefutations.lean`（角色 `audit`，分支 `audit/2558-b7-refutations`）。
- 与 `Chan.Audit.Math.LiteralRefutations` 分开的原因：`Chan.Audit.Literal.MainlinePen` 导入主干笔定义模块 `Chan.Defs.Base.Pen`，而 `Chan.Audit.Math.LiteralRefutations` 所导入的字面模块均不依赖主线模块；单列模块可避免原有十一条否定增加主线依赖。
- 导入道核验：`formal_math/verification/runner/run.py` 的 `allowed_edge` 将 `Chan.Audit.Math.*` 归入 `AUDIT_LANES`（`Chan.Audit` 道），允许导入 `FOUNDATION | PROOF_LANES | AUDIT_LANES`，包含 `Chan.Audit.Literal` 与 `Chan.Defs`，且受锁模块不得反向导入未受锁模块。
- 路径边界：仅改动 `formal_math/Chan/Audit/Math/` 下两份文件，未触及 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/Literal/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、`lakefile.toml` 与旧目录 `formal/`。

## 两条否定定理与补充见证清单

全部位于模块 `formal_math/Chan/Audit/Math/MainlinePenRefutations.lean`（命名空间 `Chan.Audit.Math.MainlinePenRefutations`）：

| 全限定名 | 类别 | 陈述 | 公理依赖 |
| :--- | :--- | :--- | :--- |
| `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral` | 主否定定理（`077:40`） | `¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral` | `[propext]` |
| `Chan.Audit.Math.MainlinePenRefutations.w7c_two_valid_pen_decomps` | 首端不同见证（`W7c`） | `let fs := scanLocalFractals exW7c; let c1 := [fs[0]'_, fs[3]'_]; let c2 := [fs[1]'_, fs[2]'_, fs[3]'_]; c1 ≠ c2 ∧ ValidPenDecomp oldPenRule exW7c c1 ∧ ValidPenDecomp oldPenRule exW7c c2` | `[propext]` |
| `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6` | 同首端补充否定（`F6`） | `¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral` | `[propext, Quot.sound]` |
| `Chan.Audit.Math.MainlinePenRefutations.f6_sameStart_two_valid_pen_decomps` | 同首端见证（`F6`） | `let fs := scanLocalFractals exF6; let d1 := [fs[0]'_, fs[1]'_, fs[2]'_]; let d2 := [fs[0]'_, fs[3]'_]; d1 ≠ d2 ∧ d1.head? = d2.head? ∧ ValidPenDecomp oldPenRule exF6 d1 ∧ ValidPenDecomp oldPenRule exF6 d2` | `[propext, Quot.sound]` |
| `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral` | 主否定定理（`091:28`） | `¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` | `[propext]` |
| `Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some` | 正向补充见证（`W8c`） | `IsInclusionFree exW8c ∧ exW8c ≠ [] ∧ penOnlineState oldPenRule exW8c .preferEarlier = some ⟨.up, .extending⟩` | `[propext]` |

其余五个具名辅助前提定理：

- `Chan.Audit.Math.MainlinePenRefutations.exW7c_inclusionFree`：`IsInclusionFree exW7c`（公理 `[propext]`）
- `Chan.Audit.Math.MainlinePenRefutations.exF6_inclusionFree`：`IsInclusionFree exF6`（公理 `[propext, Quot.sound]`）
- `Chan.Audit.Math.MainlinePenRefutations.exW8a_inclusionFree`：`IsInclusionFree exW8a`（公理 `[propext]`）
- `Chan.Audit.Math.MainlinePenRefutations.exW8a_nonempty`：`exW8a ≠ []`（公理 `[propext]`）
- `Chan.Audit.Math.MainlinePenRefutations.exW8a_penOnlineState_none`：`penOnlineState oldPenRule exW8a .preferEarlier = none`（公理 `[propext]`）

范围口径：两条否定针对的是相对主干 `Chan.Defs.Base.ValidPenDecomp` 与 `Chan.Defs.Base.penOnlineState` 的未附加前提字面读法，不表示原文表述有误。第一条不否定固定解析函数 `Chan.Defs.Base.parsePens` 的确定性，也不与 #2560 所证带前提唯一性（无包含、相邻局部分型均能成笔）相矛盾；第二条否定的是非空历史上任何当下均落入某一笔的字面读法，在首个局部分型出现之前主干显式返回 `none`，`W8c` 正向补充见证说明该命题并非因陈述过强而平凡为假。

## 见证数据与主干已有数据的对应

审计道不得导入测试道，因此四份 #2321 见证数据在本模块内重新定义，并在仓外以 `decide` 核验其与主干 `ChanTest` 已有原始 K 线列表逐项相等（且四份数据经 `Chan.Defs.Base.klineNormalize ⟨.up⟩` 后均无包含合并，与 `ChanTest.Fm10dBaseRegressions.indexed` 结果相等）：

- `Chan.Audit.Math.MainlinePenRefutations.rawW7c`（13 根）：与 `ChanTest.Fm10dBaseRegressions.w7c` 及 `ChanTest.Closeout2321Regressions.w7c` 相同；`scanLocalFractals exW7c` 扫出 4 个分型，中心下标依次为 `1, 3, 7, 11`，两条合法链分别取中心 `[1, 11]` 与 `[3, 7, 11]`。
- `Chan.Audit.Math.MainlinePenRefutations.rawF6`（12 根）：与 `ChanTest.Fm10dBaseRegressionsB.f6` 相同；`scanLocalFractals exF6` 扫出 4 个分型，中心下标依次为 `1, 5, 9, 10`，两条同首端合法链分别取中心 `[1, 5, 9]` 与 `[1, 10]`。
- `Chan.Audit.Math.MainlinePenRefutations.rawW8a`（2 根，`[(0, 10), (2, 12)]`）：与 `ChanTest.Fm10dBaseRegressions.w8a` 及 `ChanTest.Closeout2321Regressions.w8a` 相同；无局部分型且 `penPivots` 为空，`penOnlineState` 返回 `none`。
- `Chan.Audit.Math.MainlinePenRefutations.rawW8c`（4 根，`[(0, 10), (2, 12), (1, 11), (3, 13)]`）：与 `ChanTest.Fm10dBaseRegressionsB.w8c` 相同；`penPivots` 含顶分型（中心 `1`，极值 `12`），`penOnlineState` 返回 `some ⟨.up, .extending⟩`。

## 对仓外原件的全部改动

仓外原件为分支 `wip/fm-pre-research-mirror` 提交 `310351e9bb1757af2295fcd5e50af1e7ed694296` 的两份文件：
`pre-research/fm-pre-2558-decl/refute_b7_penDecompUniqueLiteral.lean` 与 `pre-research/fm-pre-2558-decl/refute_b7_penOnlineStateAlwaysSomeLiteral.lean`。入库时所做全部改动逐项如下：

1. 合并两份仓外文件为单模块 `formal_math/Chan/Audit/Math/MainlinePenRefutations.lean`。
2. 两份原件第 3 行 `public import Chan.Audit.Literal.PenAndSegment` 统一改为 `public import Chan.Audit.Literal.MainlinePen`。
3. 两个原命名空间 `Chan.Audit.Math.RefuteB7PenUnique` 与 `Chan.Audit.Math.RefuteB7PenOnlineState` 合并为 `Chan.Audit.Math.MainlinePenRefutations`。
4. 去重两份原件中完全相同的辅助定义 `mkBars`，保留一份于公共辅助节。
5. 三条否定定理陈述由简写 `¬ b7_penDecompUniqueLiteral` / `¬ b7_penOnlineStateAlwaysSomeLiteral` 显式写为全限定目标 `¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral` 与 `¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral`（在 `open Chan.Audit.Literal` 下类型完全一致）。
6. 按 `LiteralRefutations.lean` 体例重写模块头与全部声明文档串：补充范围限定（相对主干定义的字面读法、与 #2560 带前提唯一性的关系、`091:28` 初始无状态阶段说明、`W8c` 正向见证用途）、主干 `ChanTest` 同源数据对应及分型中心下标数值说明，所有声明名统一为全限定名，引文直接指向字面命题文档串而不重复摘录。
7. 保留全部 10 个构造定义、3 条私有子列引理与 11 条公开定理的证明体，未改任何证明逻辑。

## `LiteralRefutations.lean` 两处文档串订正

仅改动两条补充见证文档串首句的措辞，其余行与证明均未触碰：

1. `Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal`（第 312 至 313 行）：
   - 改前：
     ```lean
     /-- B-36 的补充见证（台账组 B-36，否定对象仍是
     `Chan.Audit.Literal.b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` 的前提与结论）。
     ```
   - 改后：
     ```lean
     /-- B-36 的补充见证（台账组 B-36，针对字面命题
     `Chan.Audit.Literal.b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`，本见证满足该字面命题的前提，但不满足其结论）。
     ```

2. `Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch`（第 409 至 410 行）：
   - 改前：
     ```lean
     /-- B-38 同级别分解链的补充见证（台账组 B-38，否定对象仍是
     `Chan.Audit.Literal.b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` 的前提与结论）。
     ```
   - 改后：
     ```lean
     /-- B-38 同级别分解链的补充见证（台账组 B-38，针对字面命题
     `Chan.Audit.Literal.b38_centerTheorem2ExhaustiveSameLevelDecompLiteral`，本见证满足该字面命题的前提，但不满足其结论）。
     ```

## 七步闸门读数与公理汇总

在独立检出分支 `audit/2558-b7-refutations` 上合并最新主干 `beca2bbd4b39f744ce1a535136cd449c97fa8a3f` 后，对最终提交头 `f192d08f45fc00d69d4cbb04eac1d1c298883cb1`（基线 `beca2bbd4b39f744ce1a535136cd449c97fa8a3f`，稳定 patch-id `45b5fe982830c8e8978608d8a1d3a56759100ca9`）于 OrbStack Linux 运行 `python3 -I formal_math/verification/runner/run.py`，单次运行日志全部七步通过，总退出码 `0`，末行 `FM RESULT GREEN 七步全绿`：

1. `precheck`：GREEN（0.4s，`role=audit`）
2. `fetch`：GREEN（3.0s，受信 840 个文件，内容 115 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
3. `auditor`：GREEN（4.8s，`fm_audit` sha256 `f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
4. `headers`：GREEN（0.1s，115 个文件头）
5. `shape`：GREEN（157.0s，115 个文件分 32 组库导入，4594 条命令，122 个派生目标类节点；传递闭包 3426 个模块含工具链；1762 个外部模块通过 Lake 只读缓存核验）
6. `build`：GREEN（71.8s，3774 个作业完成，115 个模块都有产物，`.lake` 全部目录项合乎形状表）
7. `env`：GREEN（7.8s，115 个模块，3564 条锁行；`statement-lock.json` 零差分）

公理与文档串核验（仓外 Lean 4.36.0 逐条检查）：
- 新增模块 11 条公开定理全部完成 `#print axioms`：8 条仅依赖 `[propext]`，3 条（`exF6_inclusionFree`、`f6_sameStart_two_valid_pen_decomps`、`refute_b7_penDecompUniqueLiteral_by_f6`）仅依赖 `[propext, Quot.sound]`；零 `sorry`、零 `native_decide`、零自定义公理、零 `set_option`。
- 文档串内出现的全部全限定声明名与组合表达式逐一经 `#check` 通过；四份见证数据与 `ChanTest` 对应声明的相等性、列表长度与分型中心下标均由 Lean 内核 `decide` 核实。

## 未做事项

- 票 #2558 涉及的台账 `formalization.yaml`（B-7 修订句收尾）与 `HISTORY.md` 更新属 `decl` 角色范围，不在本 PR 内处理。

作者模型：gemini-4-neon。

