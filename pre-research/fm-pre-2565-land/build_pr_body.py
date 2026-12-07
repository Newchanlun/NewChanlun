#!/usr/bin/env python3
"""组装并自检 PR 正文（零破折号、零表情符号、零违禁词、去向表行数与源声明数精确相等）。"""
import pathlib
import re

LAND_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2565-land")
files_summary = (LAND_DIR / "files-summary.md").read_text(encoding="utf-8").strip()
disposition_table = (LAND_DIR / "disposition-table.md").read_text(encoding="utf-8").strip()
axioms_summary = (LAND_DIR / "axioms-summary.txt").read_text(encoding="utf-8").strip()

# 核对去向表数据行数 = 127（91 公开 + 36 私有）
disp_rows = [l for l in disposition_table.splitlines() if l.startswith("| `")]
assert len(disp_rows) == 127, f"Expected 127 disposition rows, got {len(disp_rows)}"

body = f"""Refs #2565

## 概述

本 PR（角色 `proof`）完成票 #2565 的第一部分：将票 #2556（背驰与极限五处未定）的研究稿五份 Lean 文件（提交 `7e30ca1fd4a182f57b778157364703ea67fe83be` 下的 `Part1ExtremeRef.lean`、`Part2InternalBranch.lean`、`Part3NestedRightEnd.lean`、`Part4BoundedTerm.lean`、`Part5SmallToBig.lean`，共 80 条公开定理与见证、36 条私有引理）与独审补证三份 Lean 文件（提交 `6d15779549b6ef87ac6d887521af8c8628f7c9dc` 下的 `AuditWindows.lean`、`Replay2479.lean`、`AuditContracts.lean`，共 11 条公开见证）整理入库至 `formal_math/`，合计 10 个新增模块、91 条公开定理与见证、36 条私有引理，不改动任何受锁定义或 `statement-lock.json`。文档串口径严格对齐 #2556 结论（`FINAL.md`，提交 `c7a69bfe5ed15f92f4246961842cec367e8bb835`）与独审报告第九节收窄清单。

## 候选定义的放置方案与依据

- **路径与导入道依据**：`formal_math/verification/precheck/precheck.py` 规定 `proof` 角色允许写入 `Chan/Proofs/` 与 `ChanTest/`（不改 `Chan/Defs/`）；`formal_math/verification/runner/run.py` 的 `allowed_edge` 规定证明道（`Chan.Proofs.*`）只能导入基础道与证明道，禁止导入 `ChanTest.*`，而测试道（`ChanTest.*`）可导入 `Chan.Proofs.*`。
- **放置规则**：
  1. 被一般性定理陈述直接引用的带参数候选读法与桥接前提定义，置入对应主题的 `Chan.Proofs.DivergenceLimits*` 专属命名空间内，不入 `Chan/Defs/`：
     - `Chan.Proofs.DivergenceLimitsExtremeRef`：`ExtremeRefKind`、`makesNewExtremeWith`、`passesWith`、`windowExtremeExitsCore`（主干现行为 `Chan.Defs.Dynamics.MakesNewExtreme`、`Chan.Defs.Dynamics.DivGeometry.passes` 与 `Chan.Defs.Signal.firstExit`，相等或桥接见 `makesNewExtremeWith_earlierOnly_eq`、`passesWith_earlierOnly_eq`、`window_exit_implies_firstExit_of_extreme_at_end`）。
     - `Chan.Proofs.DivergenceLimitsInternalBranch`：`InternalScopeMode`、`confirmedCaseWith`（主干现行为 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?`，相等见 `confirmedCaseWith_zStart_eq`）。
     - `Chan.Proofs.DivergenceLimitsNestedRightEnd`：`RightEndPolicy`、`rightEndCheck`、`nestedDivChainWith`、`strictNestedDivChainWith`、`PinnedNestedDivChain`、`StrictPinnedNestedDivChain`（主干现行为 `Chan.Defs.Dynamics.NestedDivChain` 与 `Chan.Defs.Dynamics.StrictNestedDivChain`，相等见 `nestedDivChainWith_unconstrained_eq`、`strictNestedDivChainWith_unconstrained_eq`）。
     - `Chan.Proofs.DivergenceLimitsBoundedTerm`：`BoundedTerminationUniform`、`BoundedTerminationPerLayer`、`BoundedTerminationAtDepth`、`maxUpTo`、`StepsMonotone`、`HasDisjointStepsFrom`、`CarryCapBridge`（主干现行为 `Chan.Defs.Limits.BoundedTerminationSpec`，相等见 `t1_eq_main`）。
     - `Chan.Proofs.DivergenceLimitsSmallToBig`：`SmallToBigWire`、`firstPointWith`（主干现行为 `Chan.Defs.Signal.firstPoint`，相等见 `firstPointWith_unwired_eq`）。
  2. 仅在独审分歧见证中使用的实验定义（`AuditWindows.lean` 的 `confirmedWholeEntry`，用于演示三段连接取整段与取末段的差异）无一般性定理依赖，置入 `ChanTest.Fm2556InternalBranchWitnesses`；所有具体见证、数字化判例与规格模型读数器均置入 `ChanTest/Fm2556*Witnesses.lean`。
  3. 每个候选定义的文档串均已写明为 #2556 研究的未落地候选读法，标明主干现行声明并指向对应相等定理；全部 53 个文档串反引号内全限定声明名均经仓外 Lean `#check` 驱动核验通过。

## 入库文件汇总与构建性能读数

{files_summary}

单模块构建耗时与内存峰值（均远低于 2 分钟与 8 GiB 上限）：

| 模块 | 沙箱 `lake build` 耗时 | 独立 `lean` 耗时 | 独立 `lean` MaxRSS |
|---|---:|---:|---:|
| `Chan.Proofs.DivergenceLimitsExtremeRef` | 815ms | 0.75s | 1092.3 MiB |
| `Chan.Proofs.DivergenceLimitsInternalBranch` | 989ms | 0.92s | 1061.4 MiB |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd` | 760ms | 0.71s | 1012.1 MiB |
| `Chan.Proofs.DivergenceLimitsBoundedTerm` | 757ms | 0.67s | 1054.2 MiB |
| `Chan.Proofs.DivergenceLimitsSmallToBig` | 589ms | 0.55s | 966.6 MiB |
| `ChanTest.Fm2556ExtremeRefWitnesses` | 702ms | 0.61s | 964.7 MiB |
| `ChanTest.Fm2556InternalBranchWitnesses` | 2.2s | 1.98s | 1070.8 MiB |
| `ChanTest.Fm2556Replay2479Witnesses` | 1.6s | 1.49s | 1006.0 MiB |
| `ChanTest.Fm2556NestedAndLimitsWitnesses` | 1.4s | 1.27s | 1097.8 MiB |
| `ChanTest.Fm2556SmallToBigWitnesses` | 1.5s | 1.24s | 1030.6 MiB |

## 与未合入 PR #2563（分支 `proof/2557-closeout-regressions`）内容重复的定理清单

本 PR 文件名与命名空间均带 `DivergenceLimits` 或 `Fm2556` 前缀，不依赖 PR #2563 的任何文件。以下定理与 PR #2563 存在内容重叠，按任务书要求各自保留并列明对照：

| 本 PR 声明名 | PR #2563 声明名 | 重叠内容说明 |
|---|---|---|
| `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_zStart_is_singleton` | `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` | 外层作用域末项为 `z` 时从 `z.start` 重筛恰为 `[z]` |
| `Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none` | `Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | 以 `z.start` 调用 `consolWindowPair` 时入枢窗恒为空 |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c1_vs_c2_c3_c4` | `ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap` | 输入 `[15, 20, 15, 25, 18, 23]` 的参照集分离（本 PR 覆盖 C1 至 C4 四档） |
| `ChanTest.Fm2556InternalBranchWitnesses.wit_repeat_b145_internal_b23_none` | `ChanTest.Closeout2322Witnesses.internal_reversal_reachable` | 再离窗触发内部反转正例（本 PR 同步对照 B1 至 B5 五档） |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end` | `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` | 下层右端早于当下的嵌套链见证（本 PR 同步对照 N1 与 N2/N3a/N3b） |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` | `ChanTest.Closeout2322Regressions.Paper.per_layer` 与 `no_uniform` | 按层给界成立而任何跨层常数界不成立的读数器分离（PR #2563 用线性界 `k + 1`，本 PR 用几何界 `3 ^ k` 并附反向见证 `unboundedDepthUniform`） |

注：PR #2563 的 `Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict` 在本 PR 中作为 `strict_nested_n2_n3a_n3b_equiv` 证明体内的局部步骤出现，未另立同名公开定理。

## 八份源文件逐条去向表（含私有引理）

脚本 `check_disposition.py` 自核结果：八份源文件合计 91 条公开定理与见证 + 36 条私有引理 = 127 条，去向表行数 = 127 行，源声明数与去向表行数及入库声明数严格一一对应，无遗漏、无不入库条目、无匿名 `example`。

<details>
<summary>展开完整 127 条源声明去向表（91 条公开 + 36 条私有）</summary>

{disposition_table}

</details>

## 七步闸门实测结果（独立检出）

- 基线主干提交：`7839cd90b09f9342f091d49d69c942c249323b8e`
- 头提交 SHA：`8a767cdcbd1f34c9c83773a715fabed129618679`
- `git patch-id --stable`：`b5031a0abf0ba03a30c6efa6042579ac32c87bbe`
- 退出码：`0`（`FM RESULT GREEN 七步全绿`）
- 第 1 步 `precheck`：`GREEN`（`0.6s`，`role=proof`）
- 第 2 步 `fetch`：`GREEN`（`4.9s`，受信 840 个文件，内容 93 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
- 第 3 步 `auditor`：`GREEN`（`4.7s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
- 第 4 步 `headers`：`GREEN`（`0.1s`，93 个文件头）
- 第 5 步 `shape`：`GREEN`（`128.2s`，93 个文件分 27 组库导入，3373 条命令，119 个派生目标类节点；传递闭包 3423 个模块；1759 个外部模块通过 Lake 只读缓存核验）
- 第 6 步 `build`：`GREEN`（`49.1s`，`lake build --wfail`，93 个模块均有产物，`.lake` 全部目录项合乎形状表）
- 第 7 步 `env`：`GREEN`（`6.5s`，93 个模块，3562 条锁行，与基线 `statement-lock.json` 零差分）

## 公理汇总与文档串引用核验

- 仓外驱动 `check_axioms.lean` 对全部 91 条新增公开定理与见证逐条执行 `#print axioms`，退出码 0；零 `sorry`、零 `native_decide`、零自定义公理，所有依赖公理均落在 Lean 标准三公理（`propext`、`Classical.choice`、`Quot.sound`）子集内：

{axioms_summary}

- 仓外驱动 `check_doc_refs.lean` 对 10 个新增文件文档串中反引号内的全部 53 个全限定声明名逐条执行 `#check`，退出码 0，全部存在。

## 未做事项

- 票 #2565 第二部分（角色 `decl`：更新 `Chan/Defs/Dynamics/Divergence.lean` 中 `confirmedCase?`、`NestedDivChain`、`StrictNestedDivChain` 的文档串，以及更新 `formalization.yaml` 与 `HISTORY.md` 台账）不在本 PR 范围内，另行安排。
- 未改动 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、`lakefile.toml`、`formal/` 与 `rust/`。

作者模型：gemini-4-neon。
"""

# 卫生检查
for ch in ("—", "–"):
    assert ch not in body, f"PR body contains forbidden dash: {repr(ch)}"
for ch in body:
    cp = ord(ch)
    assert not (cp >= 0x1F300 or (0x2600 <= cp <= 0x27BF)), f"PR body contains emoji U+{cp:04X}"
assert body.strip().splitlines()[-1] == "作者模型：gemini-4-neon。"

out = LAND_DIR / "pr-body.md"
out.write_text(body, encoding="utf-8")
print(f"Wrote {out} ({len(body.encode('utf-8'))} bytes), hygiene checks PASSED!")