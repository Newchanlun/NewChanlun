# FM-81（#2627）审计线见证的非作者核验报告

总结论：BLOCK

## 一、核验范围与基线环境

- 核验任务书：孤立分支 `pack/w4-audit` 提交 `f5a33b2cef32bfa272459f2ffc0e361245f66835` 的 `VERIFY-FM-81.md`，实测 SHA-256 为 `687b474b01a863efa7783aaa1b89a5725fa2e5b0f6f8ebfd9dc249d7fbfe9a3a`，与任务提示一致。
- 核验对象：镜像分支 `wip/fm-pre-research-mirror` 提交 `779ee5c3261570cc1d1286224e1334973bbbb214` 下 `pre-research/fm-pre-w4-audit-draft-fm81/draft/formal_math/` 全部 5 个 Lean 文件，及同目录 `REPORT.md` 与 `draft.sha256`。
- 基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`，在 OrbStack Linux（`ubuntu`，arm64）工作目录 `/var/tmp/fm-pre-w4-audit-verify-fm81/repo` 内无 blob 稀疏浅检出（`formal_math`、`scripts`、`docs/chanlun/text/blog`）。共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未写入、未执行 `git fetch`、未建工作树。
- 依赖与工具链：从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `cp -a` 复制独占副本至 `/var/tmp/fm-pre-w4-audit-verify-fm81/repo/formal_math/.lake/packages`（7.3 GiB），经 `realpath` 与全树符号链接扫描核对，唯一符号链接为 `batteries/docs/README.md` 指向副本内部 `batteries/README.md`，无回指金源。工具链经基线 `scripts/fm_env.sh` 选定 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`。构建期间启用防外部包重编看门狗，未触写金源，未编译 Mathlib，未跑七步闸门。
- 开工时磁盘空间（`df -h`，原始记录见 `logs/df-mac.log` 与 `logs/df-orb.log`）：
  - macOS 系统数据卷 `/System/Volumes/Data`：总计 926 GiB，已用 857 GiB，可用 24 GiB（98%）。
  - 外置卷 `/Volumes/AgentStorage`：总计 931 GiB，已用 912 GiB，可用 19 GiB（98%）。
  - OrbStack 原生盘 `/var/tmp`（`/dev/vdb1`）：总计 116 GiB，已用 87 GiB，可用 30 GiB（75%）。

## 二、草稿文件 SHA-256 核对

五个草稿文件经 `gh api` 拉取后的实测 SHA-256 与起草报告 `REPORT.md` 及 `draft.sha256` 逐字符一致；参考件 `w2-2296-plan-appendix.md` 的实测 SHA-256 为 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，与 #2627 票面一致。

| 文件相对路径（`formal_math/` 下） | 实测 SHA-256 | 与起草报告一致 | 文件结论 |
|---|---|---|---|
| `Chan/Audit/Math/SegmentBoundaryRefutation.lean` | `4e8b478b98697c7738b98a852a92f83edbbc13afcd768783566478cd8db0ad52` | 是 | BLOCK |
| `Chan/Audit/Math/PrecisionRefutation.lean` | `723541e4e4c2c5e787a1204305703b6a166f328c8fdefe73a2f4c01acd39a0a1` | 是 | PASS |
| `Chan/Audit/Separation/PenRuleSeparation.lean` | `318d0595dc3a847e8bfb4a06b7efb2526de785a4764e2b998e10497a55ae5d7a` | 是 | PASS |
| `Chan/Audit/Separation/SegmentRuleSeparation.lean` | `f6eec495213bf1afd1e0bbaf7e755949dd9a001161d8ec7c86ef85c101877d85` | 是 | BLOCK |
| `Chan/Audit/Cases/SegmentStandardizationCase.lean` | `fdfe2724fa2c5b445c8be3294839184403a73f642831a6b26bf1433fb2746d49` | 是 | BLOCK |

## 三、逐文件结论与 BLOCK 明细

### 1. `Chan/Audit/Math/SegmentBoundaryRefutation.lean`：BLOCK

- BLOCK 依据：封闭核验清单第 1 条（禁止局部 `set_option`）。
- 涉及定理与行号：`case1_boundary_results` 前第 45 行 `set_option maxRecDepth 20000 in`、第 46 行 `set_option maxHeartbeats 3000000 in`。
- 差异说明：整文件 `lake build --wfail Chan.Audit.Math.SegmentBoundaryRefutation` 通过，两条定理 `#print axioms` 均仅 `[propext, Quot.sound]`，无其他违禁词；虽基线 `formal_math/verification/auditor/Auditor/Shape.lean:72-74` 允许 `maxRecDepth` 与 `maxHeartbeats`，但任务书封闭清单第 1 条明确禁止局部 `set_option`。此外，只读探针（见 `logs/05_axioms_and_options.log` 与 `logs/06_strict_probe_no_opts.log`）实测删除该两行后，在默认资源限额与完整 `lakefile.toml` 选项（`-D warningAsError=true -D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true`）下直接编译通过，说明该局部 `set_option` 在技术上也完全不必要。
- 修改建议：删除第 45 至 46 行局部 `set_option` 后重跑编译与核验即可通过。

### 2. `Chan/Audit/Math/PrecisionRefutation.lean`：PASS

- 整文件 `lake build --wfail Chan.Audit.Math.PrecisionRefutation` 通过；4 条定理 `#print axioms` 仅 `[propext]` 或 `[propext, Quot.sound]`；无任何违禁词与局部 `set_option`；清单第 2 至 5 条全部满足。

### 3. `Chan/Audit/Separation/PenRuleSeparation.lean`：PASS

- 整文件 `lake build --wfail Chan.Audit.Separation.PenRuleSeparation` 通过；6 条定理 `#print axioms` 仅 `[propext]` 或 `[propext, Quot.sound]`；无任何违禁词与局部 `set_option`；清单第 2 至 5 条全部满足。

### 4. `Chan/Audit/Separation/SegmentRuleSeparation.lean`：BLOCK

- BLOCK 依据：封闭核验清单第 1 条（禁止局部 `set_option`）。
- 涉及定理与行号：全部 7 条定理前共 7 处 14 行局部 `set_option maxRecDepth 20000 in` 与 `set_option maxHeartbeats 3000000 in`，分别位于：
  - `w9_confirm_controls`（第 29 至 30 行）
  - `w9pivot_same_confirmation_different_pivots`（第 45 至 46 行）
  - `w9_start_changes_open_cut`（第 55 至 56 行）
  - `rollback_priority_on_same_pen`（第 71 至 72 行）
  - `locked_literal_keeps_breaking_pen`（第 85 至 86 行）
  - `plan_no_gap_third_pen_does_not_revive_mainline`（第 100 至 101 行）
  - `plan_p1_1_containment_direction`（第 127 至 128 行）
- 差异说明：整文件 `lake build --wfail Chan.Audit.Separation.SegmentRuleSeparation` 通过，全部 7 条定理 `#print axioms` 仅 `[propext, Quot.sound]`，无其他违禁词；清单第 2 至 5 条满足（附第 3 条对 `plan_p1_1_containment_direction` 底层输入编码边界的观察注记）。但全部 7 处局部 `set_option` 违反封闭清单第 1 条，且只读严格探针实测删除全部 14 行后在默认资源限额与完整 `lakefile.toml` 选项下直接编译通过。
- 修改建议：删除上述 7 处共 14 行局部 `set_option` 后重跑编译与核验即可通过。

### 5. `Chan/Audit/Cases/SegmentStandardizationCase.lean`：BLOCK

- BLOCK 依据：封闭核验清单第 1 条（禁止局部 `set_option`）。
- 涉及定理与行号：`mainline_actual_joint_not_standardized_joint` 前第 19 行 `set_option maxRecDepth 20000 in`、第 20 行 `set_option maxHeartbeats 3000000 in`。
- 差异说明：整文件 `lake build --wfail Chan.Audit.Cases.SegmentStandardizationCase` 通过，定理 `#print axioms` 仅 `[propext, Quot.sound]`，无其他违禁词；清单第 2 至 5 条满足。但第 19 至 20 行局部 `set_option` 违反封闭清单第 1 条，且只读严格探针实测删除后在默认资源限额与完整 `lakefile.toml` 选项下直接编译通过。
- 修改建议：删除第 19 至 20 行局部 `set_option` 后重跑编译与核验即可通过。

## 四、逐文件逐定理五条封闭清单核验表

说明：全部 5 个模块均通过 `lake build --wfail`（另附基线已有模块 `Chan.Audit.Math.LiteralRefutations` 与 `Chan.Audit.Math.MainlinePenRefutations` 复编均通过），日志见 `logs/04_build_and_audit.log`；全部 20 条定理的 `#print axioms` 原始输出见 `logs/05_axioms_and_options.log`。五份草稿文件中均无 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`。

| 文件 | 定理名（行号） | 1. 编译、公理与禁项 | 2. 是否正是所称分离或否定 | 3. 输入来源与合法性检查 | 4. 引文 | 5. 分层与落点 |
|---|---|---|---|---|---|---|
| `SegmentBoundaryRefutation.lean` | `case1_boundary_results`（:49） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :45-46 含局部 `set_option`（可删） | 是。对应 B-6 跨界禁包含，在指定位置 `before.length` 对比全局合并（真）与分界禁合并（假），并附主线 `.main` 第 5 笔无缺口确认对照，未偷换 | 合格。点 K 线经主干 `klineNormalize ⟨.up⟩`、`parsePens oldPenRule`、`featureSeq .up` 算出并投影区间，同时证 `b6_validCase1BoundaryBool = true` 及主干 8 笔与 `segmentTrace .main` 输出，无自由手填 | 无引文 | 合格（见第五节） |
| `SegmentBoundaryRefutation.lean` | `refute_b6_case1IgnoreBoundaryBanEquivLiteral`（:62） | 文件级 BLOCK（本定理前无 `set_option`，公理 `[propext, Quot.sound]`） | 是。直接否定锁定全称命题 `b6_case1IgnoreBoundaryBanEquivLiteral`（`PenAndSegment.lean:294`），与 `formalization.yaml:339` 一致 | 合格。复用 `before`、`after` 与 `case1_boundary_results` 已证前提 | 无引文 | 合格 |
| `PrecisionRefutation.lean` | `approxEq_three_quotes`（:28） | PASS：构建过，公理 `[propext]`，无禁项与 `set_option` | 是。对应 B-8 在 `tol = 50` 下三点价邻对接近而首尾不接近 | 合格。点 K 线经主干恒等单调 `Quantizer.mapBar` 读取，无自由布尔 | 无引文 | 合格 |
| `PrecisionRefutation.lean` | `refute_b8_approxEqEquivalenceTransitivityRequirement`（:35） | PASS：构建过，公理 `[propext]`，无禁项与 `set_option` | 是。直接否定 `b8_approxEqEquivalenceTransitivityRequirement 50`（`OrderAndCenter.lean:782`） | 合格。复用 `approxEq_three_quotes` | 无引文 | 合格 |
| `PrecisionRefutation.lean` | `refute_b8_for_every_positive_tol`（:42） | PASS：构建过，公理 `[propext, Quot.sound]`，无禁项与 `set_option` | 是。对任意正整数 `tol > 0` 证伪 `b8_approxEqEquivalenceTransitivityRequirement tol`，完整覆盖 `formalization.yaml:560` | 合格。一般数学否证，对任意正整数 `tol` 经 `exactQuote.mapBar` 取点价 `0`、`tol`、`2 * tol` 纯算术反证 | 无引文 | 合格 |
| `PrecisionRefutation.lean` | `precision_changes_pen_on_synthetic_quotes`（:64） | PASS：构建过，公理 `[propext, Quot.sound]`，无禁项与 `set_option` | 是。对应 B-8 同源合成行情切换精确价与整点量化使主干消包含由 7 变 6、老笔由 1 变 0；文档串如实声明非历史中枢回放 | 合格。同一 7 根点 K 线经两份带单调性证明的主干 `Quantizer` 实例及 `klineNormalize ⟨.up⟩`、`parsePens oldPenRule` 算出 | 无引文 | 合格 |
| `PenRuleSeparation.lean` | `mainline_old_new_pen`（:28） | PASS：构建过，公理 `[propext, Quot.sound]`，无禁项与 `set_option` | 是。对应 B-7 同一行情主干新笔出 1 笔 `[(1, 5)]`，老笔与六单位规则均出 0 笔 | 合格。7 根点 K 线经主干 `klineNormalize ⟨.up⟩`、`scanLocalFractals`、`parsePens` 算出 | 无引文 | 合格 |
| `PenRuleSeparation.lean` | `literal_old_new_pen`（:38） | PASS：构建过，公理 `[propext]`，无禁项与 `set_option` | 是。同一行情在字面载体上新笔真、老笔假 | 合格。`rawLiteral` 由同一 `raw` 逐根投影区间，无自由下标或布尔 | 无引文 | 合格 |
| `PenRuleSeparation.lean` | `b7_oldNewPenRuleSeparated_witness`（:43） | PASS：构建过，公理 `[propext]`，无禁项与 `set_option` | 是。精准证成锁定存在命题 `b7_oldNewPenRuleSeparated`（`PenAndSegment.lean:372`，对应 `formalization.yaml:471`） | 合格。复用 `rawLiteral` 与 `literal_old_new_pen` | 无引文 | 合格 |
| `PenRuleSeparation.lean` | `six_bar_carrier_difference`（:48） | PASS：构建过，公理 `[propext, Quot.sound]`，无禁项与 `set_option` | 是。同一 7 根输入分离字面整列六根 `b7_lesson106PenFromBars`（真）与主干 `sixBarPenRule`（0 笔），未混同接口 | 合格。复用同一 `raw`、`merged`、`rawLiteral` | 无引文 | 合格 |
| `PenRuleSeparation.lean` | `plan_p1_2_six_raw_bars_not_six_between_extrema`（:58） | PASS：构建过，公理 `[propext, Quot.sound]`，无禁项与 `set_option` | 是。精准对应附录条目 3（P1-2）及裁定 r2 第 3.7 节首例 `[1, 0, 1, 0, 1, 0]`：字面六根为真，主干 `sixBarPenRule` 为 0 笔 | 合格。6 根点 K 线经主干 `klineNormalize ⟨.up⟩`、`parsePens sixBarPenRule` 算出并同源投影字面载体 | 无引文 | 合格 |
| `PenRuleSeparation.lean` | `plan_p1_2_merged_six_new_not_old`（:68） | PASS：构建过，公理 `[propext, Quot.sound]`，无禁项与 `set_option` | 是。精准对应附录条目 3（P1-2）及裁定 r2 第 3.7 节次例 `[1, 0, 1, 1, 0, 1, 0]`：合并后 6 根，主干与字面均新笔成立、老笔不成立 | 合格。7 根点 K 线经主干 `klineNormalize ⟨.up⟩`、`parsePens` 算出并同源投影字面载体 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `w9_confirm_controls`（:33） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :29-30 含局部 `set_option`（可删） | 是。对应 B-6 无缺口确认门分离，含 `.main` 整体对照与两组固定 `.extremeVertex` 的非主纯单开关对照，无偷换 | 合格。`w9Pens` 经点 K 线、`klineNormalize ⟨.up⟩`、`parsePens oldPenRule` 算出，`segmentBreak` 与 `segmentTrace` 均为主干定义 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `w9pivot_same_confirmation_different_pivots`（:49） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :45-46 含局部 `set_option`（可删） | 是。对应 B-6 顶点取法分离，先证 `isExtremeVertex .up = false`，固定非主 `.anyThreePens` 仅切换顶点门分离输出 | 合格。`w9PivotPens` 经点 K 线与主干消包含、成笔、分段算出 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `w9_start_changes_open_cut`（:59） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :55-56 含局部 `set_option`（可删） | 是。对应 B-6 起点依赖的具体读数，同一 `w9Pens` 在起点 0 与 3 输出不同开放段；文档串限定仅为具体起点读数，不冒充不合流定理 | 合格。同一主干 `w9Pens` 经 `segmentTrace .main` 算出 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `rollback_priority_on_same_pen`（:76） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :71-72 含局部 `set_option`（可删） | 是。对应 B-6 有缺口同笔撤回次序分离：`.main` 同笔先判分型确认，非主 `observeBreak` 先判新极值撤回返回 `none`；文档串如实说明固定分界未查顶点门 | 合格。`rollbackPens` 经点 K 线与主干流水算出，首项核对全部 9 笔终价 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `locked_literal_keeps_breaking_pen`（:89） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :85-86 含局部 `set_option`（可删） | 是。作为上条的锁定字面配套对照：证得 `segTakeThroughNewExtreme` 保留末笔且锁定字面与主线同在 9 笔确认，未误称二者分离 | 合格。`literalStrokes` 由主干 `rollbackPens` 逐笔投影端点，无手填自由结构 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `plan_no_gap_third_pen_does_not_revive_mainline`（:105） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :100-101 含局部 `set_option`（可删） | 是。精准对应附录条目 2 及裁定 r2 第 3.3 节（P0-5）：无缺口第二笔创新高时主线撤回不切、锁定字面判破坏；同价正控两臂均确认 | 合格。`crossed` 与 `tied` 均经点 K 线、主干消包含与成笔算出并同源投影字面笔列 | 无引文 | 合格 |
| `SegmentRuleSeparation.lean` | `plan_p1_1_containment_direction`（:131） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :127-128 含局部 `set_option`（可删） | 是。精准对应附录条目 3（P1-1）及裁定 r2 第 3.7 节：同一三特征元素序列上主干固定方向合并末项 `[0, 8]`、字面局部方向合并末项 `[0, 4]` | 合格（附注记）。三元素经点 K 线、`klineNormalize ⟨.down⟩`、`parsePens oldPenRule`、`featureSeq .up` 算出，无手填区间；底层 5 笔首笔向下，未过合法向上段检查，文档串已如实声明不将其当成已确认线段 | 无引文 | 合格 |
| `SegmentStandardizationCase.lean` | `mainline_actual_joint_not_standardized_joint`（:23） | BLOCK：构建过，公理 `[propext, Quot.sound]`，无禁用词，但 :19-20 含局部 `set_option`（可删） | 是。对应 B-9 主干段输出与标准化视图对照：真实出入口在 64 相接，经 `standardizeSegment` 后变为 `(0, 64)` 与 `(80, 24)` 断开；文档串注明第二段为开放段且不替代既有字面全称否证 | 合格。经点 K 线、主干消包含、成笔、`segmentTrace .main` 与 `parseSegments .main` 算出，所产出 `Segment` 均经 `segmentOfPens` 带依赖类型合法性证明 | 无引文 | 合格 |

## 五、清单第 5 条（模块分层与落点）源码依据核对

逐项对照基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 规则源码，全部 5 个草稿文件均满足分层与落点规范：

1. **分支角色与路径许可**：`formal_math/verification/precheck/precheck.py:28-39`（`ROLES[b"audit"]`）明确允许 `audit` 角色新增或修改 `formal_math/Chan/Audit/Math/`、`formal_math/Chan/Audit/Separation/`、`formal_math/Chan/Audit/Cases/` 与 `formal_math/ChanTest/`。5 个草稿文件全部落于前三个允许目录内；文件名去后缀后均满足 `precheck.py:53`（`MODULE = re.compile(rb"[A-Za-z][A-Za-z0-9_]*")`）与 `formal_math/verification/auditor/Auditor/EnvGates.lean:23-29`（`validModuleName`）。`formal_math/lakefile.toml:14-16` 对 `Chan` 库配置 `globs = ["Chan.*"]`，五个模块可自动纳入构建，无需改 `lakefile.toml`。
2. **模块依赖方向**：`formal_math/verification/runner/run.py:2733-2782`（`lane` 与 `allowed_edge`）将非 `Chan.Audit.Literal` 的 `Chan.Audit.*` 模块归入 `lane = "Chan.Audit"`（属于 `AUDIT_LANES`，`:2735`）；在 `:2774-2775` 规定 `Chan.Audit` 可导入 `FOUNDATION | PROOF_LANES | AUDIT_LANES`（即 `Chan.Defs`、`Chan.Proxy`、`Chan.Hypotheses`、`Chan.Thm`、`Chan.Proofs`、`Chan.Exec`、`Chan.Audit`、`Chan.Audit.Literal`），禁止导入 `ChanTest`、`ChanExplore`、`ChanDyn`、`ChanChallenge`、`Chan.Final`。核对 5 个草稿文件的全部导入如下，全部合规：
   - `SegmentBoundaryRefutation.lean`：`Chan.Defs.Base.Segment`（`Chan.Defs`）、`Chan.Audit.Literal.PenAndSegment`（`Chan.Audit.Literal`）。
   - `PrecisionRefutation.lean`：`Chan.Defs.Base.Pen`（`Chan.Defs`）、`Chan.Audit.Literal.OrderAndCenter`（`Chan.Audit.Literal`）。
   - `PenRuleSeparation.lean`：`Chan.Defs.Base.Pen`（`Chan.Defs`）、`Chan.Audit.Literal.PenAndSegment`（`Chan.Audit.Literal`）。
   - `SegmentRuleSeparation.lean`：`Chan.Audit.Math.SegmentBoundaryRefutation`（`Chan.Audit`）、`Chan.Audit.Literal.OrderAndCenter`（`Chan.Audit.Literal`）。
   - `SegmentStandardizationCase.lean`：`Chan.Audit.Math.SegmentBoundaryRefutation`（`Chan.Audit`）。
3. **头部与声明锁边界**：`formal_math/verification/auditor/Auditor/Headers.lean:33-62`（`headerIssues`）要求首条命令为 `module`（`:37-38`）、禁 `prelude`（`:39-40`）、禁 `meta import` 与 `import all`（`:45-48`）。5 个文件全部以 `module` 起首且只用 `public import`，无违规。`EnvGates.lean:32-33`（`lockedMod`）仅锁定 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal`、`ChanChallenge`，5 个草稿模块均在未锁域，未被任何受锁模块反向导入。
4. **同目录风格与重名检查**：同目录现有文件 `Chan/Audit/Math/LiteralRefutations.lean:32,34`、`MainlinePenRefutations.lean:34,36`、`Chan/Audit/Separation/CenterChoice.lean:15,17` 均采用 `module` + `@[expose] public section` + 与模块全名一致的 `namespace`；5 个草稿文件（含 `Chan/Audit/Cases/` 首个模块 `SegmentStandardizationCase.lean`）均严格沿用该写法。全仓扫描确认 5 个模块名及 20 条定理名与主干 `Chan/`、`ChanTest/` 现有声明零重名；局部辅助定义均封装在各自全限定命名空间下，跨模块复用的 `SegmentRuleSeparation.lean` 与 `SegmentStandardizationCase.lean` 使用了选择性 `open ... (...)`，未引发遮蔽冲突。

## 六、起草报告「不适用」「未决」、附录与台账建议核对

1. **「性质上不适用」：B-8 历史 0.08 点判例 `FM60A-031`**：**理由成立**。
   - 核对博文正本 `docs/chanlun/text/blog/081-第81课.md`：正文界标在 `:78`（`---------↑正文---------`）。`:30` 在界标前、无行首注、无行内注，原文写「1017的低点5386.47比前一分钟的5386.39点高」，确实未标明 `5386.39` 的字段（高、低、开、收）且未写标的名；`:36` 在界标前、无注，原文写「难道就那0.08的差别就可以影响整个大盘」「一定要用同一种软件」。
   - 核对基线 `formal_math/sources/cases/fm60a/inventory/cases.jsonl:31`：确实登记 `data_status: "仓内没有"`、`external_availability: "未查"`，并标出 `5386.39` 字段未明。
   - 结合 #2627 票面援引的总计划第 5.2 节例外（`081:30` 数据须有来源，否则标不可回归），建议登记 `不可回归（缺来源行情）` 成立。
2. **「未决」：B-6 历史逆势跳空两种读法**：**理由成立**。
   - 核对博文正本：`docs/chanlun/text/blog/064-第64课.md:26` 在正文界标 `:44` 前、无注，区分顺原笔跳空与突然逆势跳空（如 530 须当一段）；`docs/chanlun/text/blog/075-第75课.md:137` 在正文界标 `:54` 之后（二级旁证答疑回复），针对期货跳空写「跳空不改变任何事情，如果这缺口在线段里，还是线段；在笔里，还是笔」。
   - 主干 `Chan.Defs.Base.hasFeatureGap`（`Segment.lean:69-70`）刻画的是特征序列元素价域严格分离，而非原始 K 线逆势跳空，且主干尚无会话级跳空与虚拟三笔接口。暂标未决且拒绝用自由布尔伪造字面签名符合 #2598 第 3 项纪律。
3. **附录第七节三项**：**核对成立**。
   - 2627-1（两个字面命题之否定）：对照 `w2-2296-ruling-r2.md:160`，确指 B-9 的 `b9_standardizedStrokeSegsAlwaysConnectedLiteral` 与 `b9_standardizedAlwaysConnectedLiteral`，两证已在基线 `Chan.Audit.Math.LiteralRefutations` 入库且本次复编通过；R-7 三条否证亦已在基线 `Chan.Audit.Math.MainlinePenRefutations` 复编通过并归 B-7。起草报告对清点的订正准确。
   - 2627-2（主线与字面版撤回次序分离）：对照 `w2-2296-ruling-r2.md:153-155`，对应 P0-5 无缺口六笔链及其正控，已由 `SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline` 覆盖（待删局部 `set_option` 后可入库）；有缺口同笔例另由 `rollback_priority_on_same_pen` 与 `locked_literal_keeps_breaking_pen` 单独区分，未混用。
   - 2627-3（P1-1 与 P1-2 分离见证）：对照 `w2-2296-ruling-r2.md:199,201`，P1-1 由 `SegmentRuleSeparation.plan_p1_1_containment_direction` 覆盖（待删局部 `set_option`），P1-2 由 `PenRuleSeparation.plan_p1_2_six_raw_bars_not_six_between_extrema` 与 `plan_p1_2_merged_six_new_not_old` 覆盖（已 PASS）。
4. **各组 `audit_status` 台账建议核对**：
   - B-6 建议暂保留 `null`（目标 `"已分离"`）：**成立且审慎**。待历史逆势跳空口径单列或补齐、且 B-6 两草稿文件清掉局部 `set_option` 入库后再推进状态变更。
   - B-7 建议入库后改 `"已分离"`：**成立**。`PenRuleSeparation.lean` 已 PASS，结合基线既有 R-7 否证与不重合/破平回归，证据充分。
   - B-8 建议入库并登记 `FM60A-031` 例外后改 `"已分离"`：**成立（附注记）**。`PrecisionRefutation.lean` 已 PASS，全称数学否证与合成行情同源量化对照齐全，配合 5.2 节例外满足 `target_audit_status: "已分离"`，但台账修订文案中须明确 `precision_changes_pen_on_synthetic_quotes` 为合成行情成笔级分离、不是历史中枢回放。
   - B-9 建议保持 `"已否证"` 并可增登主干判例：**成立**（`SegmentStandardizationCase.lean` 须先移除局部 `set_option` 并重验后方可入库；原 B-9 状态已由既有两条字面全称否证支撑）。

## 七、观察

1. **局部 `set_option` 与七步闸门白名单的口径差异**：基线源码形状门 `formal_math/verification/auditor/Auditor/Shape.lean:72-74` 允许 `maxRecDepth` 与 `maxHeartbeats` 通过，这或许是起草工位加写局部 `set_option` 的原因。但本票核验任务书封闭清单第 1 条明确规定「文件里没有 …… 局部 `set_option`」，且经只读严格探针实测，三个文件共 9 处 18 行局部 `set_option` 全部删除后均在默认限额与完整 `lakefile.toml` 选项下零警告编译通过，并无实际需要。因此本次严格按封闭清单判 `BLOCK`，建议起草方直接删除全部局部 `set_option` 后复验。
2. **`plan_p1_1_containment_direction` 的底层笔表编码边界**：`planFeatureInput` 由首笔向下的 5 笔列（`12→4→8→0→4→0`）经 `featureSeq .up` 抽出三根向下笔区间 `[(4, 12), (0, 8), (0, 4)]`。该编码忠实复现了 `w2-2296-ruling-r2.md:199` 的样例与说明，但该 5 笔列本身不是合法向上线段（也未经向上段合法性判据检查）。草稿文档串已明确声明「不将该列表命名为已确认线段」，后续在 B-6 台账登记 P1-1 时应照裁定 r2 要求把这一输入编码边界一并写清。
3. **`w9_start_changes_open_cut` 的起点效应层次**：`w9Pens` 共 6 笔，由于开放段须含奇数笔且首笔方向由起点决定，起点 0（向上）最多取 `[0, 4]`、起点 3（向下）取 `[3, 5]`，这是最短有限笔列上开放段的起点敏感读数。草稿文档串已诚实限定其边界，不触及 FM-33 负责的「不同起点划分有限步后是否合流」问题。
4. **`mainline_actual_joint_not_standardized_joint` 的末段状态**：该判例第一段（笔 0 至 2）已确认，第二段（笔 3 至 7）为开放下段（`endedBy = none`）。这已足以演示主线 `segmentTrace .main` 输出经 `standardizeSegment` 后在真实共端 64 处断开为 64 与 80；若下游 FM-33 需要「相邻两段均已确认」的主干断开例，仍需在末笔 24 后补确认笔。
5. **归档方案核对**：起草报告在「归档方案」中对 `precheck.py` 的 `ROLES`、`run.py` 的 `allowed_edge` 的转述经逐行核对与基线源码一致；推荐的方案 1（保留既有 `ChanTest` 回归名、新审计见证落 `Chan/Audit/` 且不反向导入 `ChanTest`）符合分层规范。

## 八、脚本与日志清单

- `scripts/01_checkout_baseline.sh`、`logs/01_checkout.log`：OrbStack 无 blob 稀疏浅检出基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。
- `scripts/02_prepare_packages.sh`、`logs/02_prepare_packages.log`：从只读金源复制独占依赖副本并验证 `realpath` 与符号链接。
- `scripts/03_fetch_drafts.sh`、`logs/03_fetch_drafts.log`：经 `gh api` 拉取 5 份草稿与参考文档并校验 SHA-256。
- `scripts/04_build_and_audit.sh`、`logs/04_build_and_audit.log`：违禁词与局部 `set_option` 扫描，及 5 份草稿模块与 2 份基线模块带防外部包重编看门狗的 `lake build --wfail` 构建日志。
- `scripts/05_check_axioms_and_options.sh`、`logs/05_axioms_and_options.log`、`logs/06_strict_probe_no_opts.log`：全部 20 条定理 `#print axioms` 输出，以及只读去局部 `set_option` 严格探针结果。
- `logs/df-mac.log`、`logs/df-orb.log`：开工磁盘空间原始输出。
- `logs/draft_REPORT.md`、`logs/draft.sha256`：拉取留存的起草报告与校验文件副本。
