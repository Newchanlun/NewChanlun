#!/usr/bin/env python3
"""Generate and self-verify PR body for decl/2296-wording-fixes."""
from pathlib import Path
import re
import subprocess
import yaml

WORK = Path("/Volumes/AgentStorage/fm/work/fm-pre-2296-wording")
REPO = WORK / "checkout"
BASE = "e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4"
HEAD = "479b57481a69ea784588d961b18328f45a7d0bcf"
PATCH_ID = "10c336947e4a63333055bd22b0292158a497fc6f"
AUDIT_COMMIT = "c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae"

def git_show(ref: str, rel: str) -> str:
    return subprocess.check_output(["git", "-C", str(REPO), "show", f"{ref}:{rel}"], text=True)

def slice_lines(ref: str, rel: str, start: int, end: int) -> str:
    lines = git_show(ref, rel).splitlines()
    return "\n".join(lines[start - 1 : end])

def yaml_first_sent(ref: str, bid: str) -> str:
    data = yaml.safe_load(git_show(ref, "formal_math/formalization.yaml"))
    for it in data:
        if it["id"] == bid:
            return it["history_revision"].split("。", 1)[0] + "。"
    raise KeyError(bid)

def hist_first_sent(ref: str, bid: str) -> str:
    for line in git_show(ref, "formal_math/HISTORY.md").splitlines():
        if line.startswith(f"- **{bid}**（"):
            body = line.split("：", 1)[1]
            return body.split("。", 1)[0] + "。"
    raise KeyError(bid)

body = f"""Refs #2296

本 PR（角色 `decl`，分支 `decl/2296-wording-fixes`，基线提交 `{BASE}`，头提交 `{HEAD}`，相对基线 `{BASE}` 的稳定补丁哈希 `{PATCH_ID}`）订正 #2296 封闸审计（分支 `wip/fm-pre-research-mirror` 提交 `{AUDIT_COMMIT}` 之 `pre-research/fm-pre-2296-seal-audit/审计.md` 丙4 第 1、2 项）核出的五处文档串与台账首句表述过强问题。本次改动只涉及两处 Lean 文档串与三组台账首句，不修改任何声明的陈述或定义体，`formal_math/statement-lock.json` 零差分。

## 一、改动文件清单

相对基线 `{BASE}` 在提交 `{HEAD}` 改动四个文件：

1. `formal_math/Chan/Defs/Path/History.lean`（`+1 / -1` 行，仅改 `Chan.Defs.Path.RevisionCount` 文档串）
2. `formal_math/Chan/Defs/Level/Canonical.lean`（`+2 / -1` 行，仅改 `Chan.Defs.Level.IsGlobalCanonical` 文档串）
3. `formal_math/formalization.yaml`（`+3 / -3` 行，仅改 `B-3`、`B-19`、`B-20` 三条的 `history_revision` 首句）
4. `formal_math/HISTORY.md`（`+3 / -3` 行，仅同步改 `B-3`、`B-19`、`B-20` 三条首句）

## 二、五处改前改后原文与反例

### 1. `formal_math/Chan/Defs/Path/History.lean`：`Chan.Defs.Path.RevisionCount` 文档串

改前（提交 `{BASE}` 第 89 至 90 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Path/History.lean", 89, 90)}
```

改后（提交 `{HEAD}` 第 89 至 90 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Path/History.lean", 89, 90)}
```

反例与核验（审计脚本 `pre-research/fm-pre-2296-seal-audit/scripts/contract-tests.lean` 第 26 至 27 行，以及本工作目录 `scripts/counterexamples.lean` 的 `ce1_revisionCount_bare` 与 `ok1_revisionCount_measure`，在提交 `{HEAD}` 通过 Lean 4.36.0 核验）：
```lean
theorem ce1_revisionCount_bare :
    ∃ r : Chan.Defs.Path.RevisionCount, r.rewritten = 0 ∧ r.deepest = some 1 :=
  ⟨⟨0, some 1⟩, rfl, rfl⟩
```
裸构造允许 `rewritten = 0` 且 `deepest = some 1`；零修订时 `deepest = none` 由 `Chan.Defs.Path.RevisionCount.measure` 的输出满足（`ok1_revisionCount_measure` 已证）。

### 2. `formal_math/Chan/Defs/Level/Canonical.lean`：`Chan.Defs.Level.IsGlobalCanonical` 文档串

改前（提交 `{BASE}` 第 71 至 75 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Level/Canonical.lean", 71, 75)}
```

改后（提交 `{HEAD}` 第 71 至 76 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Level/Canonical.lean", 71, 76)}
```

反例（审计脚本 `pre-research/fm-pre-2296-seal-audit/scripts/contract-tests.lean` 第 31 至 35 行，以及本工作目录 `scripts/counterexamples.lean` 的 `ce2_isGlobalCanonical_constTrue`，在提交 `{HEAD}` 通过 Lean 4.36.0 核验）：
```lean
theorem ce2_isGlobalCanonical_constTrue {{P : Type u}} [LinearOrder P]
    {{r : Chan.Defs.Level.BlockRule}} {{dir : Chan.Defs.Level.CoarseDirPolicy}}
    {{base : Chan.Defs.Alt.AltSeq P}} (t : Chan.Defs.Level.LevelTower r dir base) :
    ¬ Chan.Defs.Level.IsGlobalCanonical (fun _ _ => True) t := by
  intro h
  exact h.2 t h.1 trivial
```
`Chan.Defs.Level.IsGlobalCanonical` 只接收 `pref : Chan.Defs.Level.GlobalPref`，传入恒真关系可通过类型检查并使谓词对任意塔不成立；由类型强制 `Chan.Defs.Level.GlobalPrefLaws` 的声明是 `Chan.Defs.Level.IsGlobalCanonicalBy`。

### 3. 台账 `B-3` 首句：`formal_math/formalization.yaml` 第 207 行与 `formal_math/HISTORY.md` 第 7 行

`formal_math/formalization.yaml` 第 207 行首句改前（提交 `{BASE}`）：
```text
{yaml_first_sent(BASE, "B-3")}
```

`formal_math/formalization.yaml` 第 207 行首句改后（提交 `{HEAD}`）：
```text
{yaml_first_sent(HEAD, "B-3")}
```

`formal_math/HISTORY.md` 第 7 行首句改前（提交 `{BASE}`）：
```text
{hist_first_sent(BASE, "B-3")}
```

`formal_math/HISTORY.md` 第 7 行首句改后（提交 `{HEAD}`）：
```text
{hist_first_sent(HEAD, "B-3")}
```

反例与声明核对（`formal_math/Chan/Defs/Dynamics/ForceSpec.lean` 第 103 行 `Chan.Defs.Dynamics.ForceCompareMode` 与第 110 行 `Chan.Defs.Dynamics.forceWeaker`，本工作目录 `scripts/counterexamples.lean` 的 `ce3_forceWeaker_modes_separate`，在提交 `{HEAD}` 通过 Lean 4.36.0 核验）：
```lean
theorem ce3_forceWeaker_modes_separate :
    Chan.Defs.Dynamics.evalForce specEqForce ([0, 1, 2] : List ℚ) .up .earlier = some 1 ∧
    Chan.Defs.Dynamics.evalForce specEqForce ([0, 1, 2] : List ℚ) .up .later = some 1 ∧
    Chan.Defs.Dynamics.forceWeaker Chan.Defs.Dynamics.ForceCompareMode.nonStrict specEqForce ([0, 1, 2] : List ℚ) .up = true ∧
    Chan.Defs.Dynamics.forceWeaker Chan.Defs.Dynamics.ForceCompareMode.strict specEqForce ([0, 1, 2] : List ℚ) .up = false := by
  decide +kernel
```
两段力度读数相等时，`Chan.Defs.Dynamics.ForceCompareMode.nonStrict` 判真而 `Chan.Defs.Dynamics.ForceCompareMode.strict` 判假；`formal_math/Chan/Defs/Dynamics/Divergence.lean` 中上列 22 条声明各自显式接收 `mode` 参数，未固定其中一种模式。

### 4. 台账 `B-19` 首句：`formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行

`formal_math/formalization.yaml` 第 1304 行首句改前（提交 `{BASE}`）：
```text
{yaml_first_sent(BASE, "B-19")}
```

`formal_math/formalization.yaml` 第 1304 行首句改后（提交 `{HEAD}`）：
```text
{yaml_first_sent(HEAD, "B-19")}
```

`formal_math/HISTORY.md` 第 23 行首句改前（提交 `{BASE}`）：
```text
{hist_first_sent(BASE, "B-19")}
```

`formal_math/HISTORY.md` 第 23 行首句改后（提交 `{HEAD}`）：
```text
{hist_first_sent(HEAD, "B-19")}
```

反例（`formal_math/Chan/Defs/Dynamics/Divergence.lean` 第 110 行 `Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?`，本工作目录 `scripts/counterexamples.lean` 的 `ce4_trendWindowOfDecomp_direct`，在提交 `{HEAD}` 通过 Lean 4.36.0 核验）：
```lean
theorem ce4_trendWindowOfDecomp_direct :
    (Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? b19Decomp b19Prev b19Curr ⟨7, 8, by decide⟩).isSome = true ∧
    ∀ (dir : CoarseDirPolicy) (base : AltSeq ℚ) (t : LevelTower ruleAlwaysNone dir base)
      (certify : (xs : List (Seg ℚ)) → (marks : List Nat) → Option (StageLedger ruleAlwaysNone 1 xs marks)),
      ValidDecomp t = true → Decomposition.ofTowerStage? t 1 certify ≠ some b19Decomp
```
直接构造的 `b19Decomp`（`rule := ruleAlwaysNone`，`depth := 1`，`marks := [0]`）不能从任何合法塔经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 提取，但 `Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?` 仍对其成功返回窗口。

### 5. 台账 `B-20` 首句：`formal_math/formalization.yaml` 第 1348 行与 `formal_math/HISTORY.md` 第 24 行

`formal_math/formalization.yaml` 第 1348 行首句改前（提交 `{BASE}`）：
```text
{yaml_first_sent(BASE, "B-20")}
```

`formal_math/formalization.yaml` 第 1348 行首句改后（提交 `{HEAD}`）：
```text
{yaml_first_sent(HEAD, "B-20")}
```

`formal_math/HISTORY.md` 第 24 行首句改前（提交 `{BASE}`）：
```text
{hist_first_sent(BASE, "B-20")}
```

`formal_math/HISTORY.md` 第 24 行首句改后（提交 `{HEAD}`）：
```text
{hist_first_sent(HEAD, "B-20")}
```

反例（`formal_math/Chan/Defs/Dynamics/Divergence.lean` 第 466 行 `Chan.Defs.Dynamics.NestedDivChain` 与第 481 行 `Chan.Defs.Dynamics.StrictNestedDivChain`，本工作目录 `scripts/counterexamples.lean` 的 `ce5a_nested_skips_equal_nonzero` 与 `ce5b_strict_nonzero_depth`，在提交 `{HEAD}` 通过 Lean 4.36.0 核验）：
```lean
theorem ce5a_nested_skips_equal_nonzero :
    Chan.Defs.Dynamics.NestedDivChain ruleAlwaysNone analyseNest20 0 hNest .up specNest20 .strict
      [(3, ⟨4, 6, by decide⟩), (1, ⟨4, 6, by decide⟩)] = true ∧
    Chan.Defs.Dynamics.StrictNestedDivChain ruleAlwaysNone analyseNest20 0 hNest .up specNest20 .strict
      [(3, ⟨4, 6, by decide⟩), (1, ⟨4, 6, by decide⟩)] = false

theorem ce5b_strict_nonzero_depth :
    Chan.Defs.Dynamics.StrictNestedDivChain ruleAlwaysNone analyseNest20Strict 0 hNest .up specNest20 .strict
      [(2, ⟨4, 6, by decide⟩), (1, ⟨4, 5, by decide⟩)] = true
```
`ce5a_nested_skips_equal_nonzero` 证主链 `Chan.Defs.Dynamics.NestedDivChain` 允许跳层（3 至 1）、允许跨度相等（`[4, 6]` 至 `[4, 6]`）且末层非 0；`ce5b_strict_nonzero_depth` 证严格链 `Chan.Defs.Dynamics.StrictNestedDivChain` 要求连续递降与跨度真包含，但末层为 1（非 0）时同样判真。`B-20` 原后文关于 `w17a_rejects_unobserved_lower_span` 与右端点界限的内容保留不变。

## 三、核验读数（运行头 `{HEAD}`，基线 `{BASE}`）

1. **机械检查**（`scripts/mechanical_check.py`，运行头 `{HEAD}`，退出码 `0`）：
   - 改动路径精确匹配上列 4 个文件。
   - `formal_math/Chan/Defs/Path/History.lean`：仅剥除注释字节数基线 `4000` / 头 `4000`（相等）；剥除注释再删空行并规范化行尾空白字节数基线 `3959` / 头 `3959`（相等）；既有 `[NNN:LL]` 引文行保留 `14` 条未改。
   - `formal_math/Chan/Defs/Level/Canonical.lean`：仅剥除注释字节数基线 `2878` / 头 `2878`（相等）；剥除注释再删空行并规范化行尾空白字节数基线 `2851` / 头 `2851`（相等）；既有 `[NNN:LL]` 引文行保留 `9` 条未改。
   - `formal_math/statement-lock.json`：零差分。
   - `formal_math/formalization.yaml`：46 条目仅 `B-3`、`B-19`、`B-20` 三条的 `history_revision` 首句改动（原始差分 6 行），`disposition`、`delivery_state`、`audit_status`、`target_audit_status` 四个状态字段与其余 43 条目未改；35 条非空 `history_revision` 与 `formal_math/HISTORY.md` 去掉反引号与加粗后在基线 `{BASE}` 与提交 `{HEAD}` 上逐条一致（`35/35`）；`380/380` 条 YAML 博文引文匹配 `docs/chanlun/text/blog/`。
   - 新写与改动文字中零破折号。
2. **Lean 名称 `#check` 与反例检查**（`scripts/run_lean_checks.sh`，Lean 4.36.0，基于提交 `{HEAD}` 七步构建产物）：
   - `scripts/check_refs.lean`：退出码 `0`（输出 `146` 行，核验 `39` 个全限定声明名与 `7` 项简称及投影，0 失败）。
   - `scripts/counterexamples.lean`：退出码 `0`（输出 `0` 行，0 错误、0 告警，核验上列 `7` 条定理：`ce1_revisionCount_bare`、`ok1_revisionCount_measure`、`ce2_isGlobalCanonical_constTrue`、`ce3_forceWeaker_modes_separate`、`ce4_trendWindowOfDecomp_direct`、`ce5a_nested_skips_equal_nonzero`、`ce5b_strict_nonzero_depth`）。
3. **DevSkim**（`scripts/run_devskim.sh`，缓存镜像 `devskim-scanner:1.0.90`，工具版本 `1.0.90+fb2d676ce4`，运行头 `{HEAD}`）：
   - 扫描、误报校验与基线门退出码 `0`；SARIF 发现 `0`，经审误报剔除 `0`、剩余 `0`，相对 `.github/devskim-baseline.json` 零新增；未改动 `.github/devskim-reviewed-1488.json`。
4. **七步闸门**（`scripts/run_gates.sh`，`formal_math/verification/runner/run.py`，角色 `decl`，基线 `{BASE}`，运行头 `{HEAD}`，Orb 独占 ext4 卷 `/var/tmp/fm-pre-2296-wording-volume/packages`）：
   - 总退出码 `0`，结果 `FM RESULT GREEN 七步全绿`。
   - 第 1 步 `precheck`：GREEN `0.6s`（`role=decl`）。
   - 第 2 步 `fetch`：GREEN `1.4s`（受信 840 个文件，127 个模块，9 个依赖缓存，核验 1519 棵 Git 树）。
   - 第 3 步 `auditor`：GREEN `4.9s`（`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）。
   - 第 4 步 `headers`：GREEN `0.1s`（127 个文件头）。
   - 第 5 步 `shape`：GREEN `129.6s`（127 个文件分 33 组，5195 条命令，122 个派生目标类节点，3426 个模块传递闭包，1762 个外部模块通过只读缓存核验）。
   - 第 6 步 `build`：GREEN `91.1s`（3798 作业，127 个模块产物合乎形状表）。
   - 第 7 步 `env`：GREEN `6.2s`（127 个模块，3564 条锁行，声明锁零差分）。

## 四、未做事项

- 未修改任何受锁声明的陈述或定义体，未修改 `formal_math/statement-lock.json`。
- 未修改上述五处之外的其他文档串、台账条目及四个状态字段（`disposition`、`delivery_state`、`audit_status`、`target_audit_status`）。
- 未修改 `.github/devskim-reviewed-1488.json` 与分支保护规则。
- 未触碰旧目录 `formal/`、只读缓存与 Mac 主检出目录。
- 未在 macOS 本机运行 `cargo` 或 `rustc`。
- 未运行远端托管 CI 与非作者独立验收评审。

作者模型：gemini-4-neon。
"""

out_path = WORK / "logs/pr_body.md"
out_path.write_text(body, encoding="utf-8")

# Self-verify prose outside fenced code blocks
prose_parts = re.split(r"```.*?```", body, flags=re.S)
prose = "\n".join(prose_parts)
prose_no_inline = re.sub(r"``.*?``|`[^`]*`", "", prose)

for bad in ("—", "–", "--", "现头", "最新主干", "未合入"):
    assert bad not in prose_no_inline, f"Forbidden token {bad!r} found in PR body prose!"
for bad in ("—", "–"):
    assert bad not in prose, f"Dash {bad!r} found in PR body prose!"
for bad in ("全部", "均", "统一"):
    if bad in prose_no_inline:
        raise AssertionError(f"Check vague quantifier {bad!r} in PR body prose!")

assert body.startswith("Refs #2296\n"), "Must start with Refs #2296"
assert body.splitlines()[-1] == "作者模型：gemini-4-neon。", f"Bad last line: {body.splitlines()[-1]!r}"
assert len(body) <= 65536, "PR body too long"
print(f"Generated and verified {out_path} ({len(body)} chars, {len(body.splitlines())} lines). Zero dashes, zero forbidden tokens!")
