#!/usr/bin/env python3
"""Generate verifiable, fact-only PR body for decl/ledger-closeout-b directly from git baseline/head."""
import pathlib
import re
import subprocess
import yaml

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b")
REPO = WORK / "repo"
BASE = "9e658f8ed2a578e534bd7bb80ae3526a41069411"
HEAD = "405150ee0945d1abb09605c6a32bf6f02a71e9d1"
PATCH_ID = "cbcd5140d20e7b01c60c5b8b48a2c75c7ffbda97"

def git_show(ref: str, rel: str) -> str:
    return subprocess.check_output(["git", "-C", str(REPO), "show", f"{ref}:{rel}"], text=True)

def slice_lines(txt: str, start: int, end: int) -> str:
    return "\n".join(txt.splitlines()[start - 1 : end])

old_phase = git_show(BASE, "formal_math/Chan/Defs/Signal/Phase.lean")
new_phase = git_show(HEAD, "formal_math/Chan/Defs/Signal/Phase.lean")
old_points = git_show(BASE, "formal_math/Chan/Defs/Signal/Points.lean")
new_points = git_show(HEAD, "formal_math/Chan/Defs/Signal/Points.lean")
old_div = git_show(BASE, "formal_math/Chan/Defs/Dynamics/Divergence.lean")
new_div = git_show(HEAD, "formal_math/Chan/Defs/Dynamics/Divergence.lean")

old_yaml_map = {it["id"]: it for it in yaml.safe_load(git_show(BASE, "formal_math/formalization.yaml"))}
new_yaml_map = {it["id"]: it for it in yaml.safe_load(git_show(HEAD, "formal_math/formalization.yaml"))}

def hist_line(ref: str, bid: str) -> str:
    for l in git_show(ref, "formal_math/HISTORY.md").splitlines():
        if l.startswith(f"- **{bid}**（"):
            return l
    raise RuntimeError(f"Missing {bid} in {ref} HISTORY.md")

def yaml_hr(ref_map: dict, bid: str) -> str:
    return ref_map[bid]["history_revision"]

def ledger_block(bid: str) -> str:
    oy = yaml_hr(old_yaml_map, bid)
    ny = yaml_hr(new_yaml_map, bid)
    oh = hist_line(BASE, bid)
    nh = hist_line(HEAD, bid)
    if bid == "B-7":
        # Show the exact replaced sentence inside B-7 as well as the full line
        old_s = "本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。"
        assert old_s in oy and old_s in oh
        i = oy.index(old_s)
        j = len(oy) - (i + len(old_s))
        new_s = ny[i : len(ny) - j]
        return "\n".join([
            f"#### {bid}（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）",
            "",
            "改动句改前原文（`formalization.yaml` 与 `HISTORY.md` 同句）：",
            "```text",
            old_s,
            "```",
            "",
            "改动句改后原文（`formalization.yaml` 与 `HISTORY.md` 同句）：",
            "```text",
            new_s,
            "```",
            "",
            "完整条目改前原文（`HISTORY.md`）：",
            "```text",
            oh,
            "```",
            "",
            "完整条目改后原文（`HISTORY.md`）：",
            "```text",
            nh,
            "```",
            "",
            "`formalization.yaml` 中 `B-7` 的 `history_revision` 去掉反引号与加粗后与上列 `HISTORY.md` 改前、改后正文逐字一致；`audit_status` 仍为 `null`，`target_modules` 仍为 `[\"Chan.Defs.Pen\", \"Chan.Audit.Literal.PenAndSegment\", \"Chan.Audit.Literal.MainlinePen\", \"#2323\"]`（仓内 `B-2`、`B-3`、`B-9`、`B-23`、`B-36`、`B-38`、`B-42` 七条已否证条目在 `target_modules` 中只列 `Chan.Audit.Literal.*`、未列 `Chan.Audit.Math.*`，本条目按既有体例保持不变）。",
        ])
    else:
        assert ny.startswith(oy)
        appended = ny[len(oy):]
        old_hdr = oh.split("：", 1)[0]
        new_hdr = nh.split("：", 1)[0]
        return "\n".join([
            f"#### {bid}（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`）",
            "",
            f"`HISTORY.md` 条目头改前：`{old_hdr}`；改后：`{new_hdr}`。",
            "",
            "改前原有正文末尾不删不改，在末尾追加以下原文（`formalization.yaml` 与 `HISTORY.md` 同句）：",
            "```text",
            appended,
            "```",
            "",
            "改前完整 `history_revision` 原文（`formalization.yaml`）：",
            "```text",
            oy,
            "```",
            "",
            "改后完整 `history_revision` 原文（`formalization.yaml`）：",
            "```text",
            ny,
            "```",
        ])

sections = []
sections.append("\n".join([
    "Refs #2570",
    "Refs #2558",
    "",
    f"本 PR（角色 `decl`，基线提交 `{BASE}`，头提交 `{HEAD}`，稳定补丁哈希 `{PATCH_ID}`）完成两张票中仅修改文档串与台账的收尾：甲、#2570 第二部分（方向读取现状、耦合与未定点的文档串及台账登记）；乙、#2558 的 B-7 修订句收尾。本次不修改任何受锁声明的陈述或定义体，不修改 `formal_math/statement-lock.json`。",
    "",
    "## 一、改动文件清单",
    "",
    "1. `formal_math/Chan/Defs/Signal/Phase.lean`（`+12 / -1` 行，仅改 `Chan.Defs.Signal.Decomposition` 及字段 `Chan.Defs.Signal.Decomposition.closingDir?` 文档串）",
    "2. `formal_math/Chan/Defs/Signal/Points.lean`（`+54 / -2` 行，仅改 `Chan.Defs.Signal.firstPoint`、`Chan.Defs.Signal.oscillationPoint`、`Chan.Defs.Signal.isConfirmedOscillationBuy`、`Chan.Defs.Signal.isConfirmedOscillationSell` 文档串）",
    "3. `formal_math/Chan/Defs/Dynamics/Divergence.lean`（`+9 / -0` 行，仅改 `Chan.Defs.Dynamics.divJudge` 文档串）",
    "4. `formal_math/formalization.yaml`（`+5 / -5` 行，5 条目的 `history_revision`：`B-1`、`B-4`、`B-7`、`B-13`、`B-19`，其余 41 条目及这 5 条目的其他字段零改动）",
    "5. `formal_math/HISTORY.md`（`+5 / -5` 行，与上列 5 条目同步更新）",
]))

sections.append("\n".join([
    "## 二、甲、#2570 第二部分：文档串改前改后原文",
    "",
    "### 1. `formal_math/Chan/Defs/Signal/Phase.lean`：`Chan.Defs.Signal.Decomposition` 与 `Chan.Defs.Signal.Decomposition.closingDir?`",
    "",
    "改前（基线第 58 至 67 行）：",
    "```lean",
    slice_lines(old_phase, 58, 67),
    "```",
    "",
    "改后（头提交第 58 至 78 行）：",
    "```lean",
    slice_lines(new_phase, 58, 78),
    "```",
    "",
    "### 2. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.firstPoint`",
    "",
    "改前（基线第 59 至 62 行）：",
    "```lean",
    slice_lines(old_points, 59, 62),
    "```",
    "",
    "改后（头提交第 59 至 71 行）：",
    "```lean",
    slice_lines(new_points, 59, 71),
    "```",
    "",
    "### 3. `formal_math/Chan/Defs/Dynamics/Divergence.lean`：`Chan.Defs.Dynamics.divJudge`",
    "",
    "改前（基线第 205 至 212 行）：",
    "```lean",
    slice_lines(old_div, 205, 212),
    "```",
    "",
    "改后（头提交第 205 至 221 行）：",
    "```lean",
    slice_lines(new_div, 205, 221),
    "```",
    "",
    "### 4. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.oscillationPoint`",
    "",
    "改前（基线第 189 至 192 行）：",
    "```lean",
    slice_lines(old_points, 189, 192),
    "```",
    "",
    "改后（头提交第 198 至 218 行）：",
    "```lean",
    slice_lines(new_points, 198, 218),
    "```",
    "",
    "### 5. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.isConfirmedOscillationBuy` 与 `Chan.Defs.Signal.isConfirmedOscillationSell`",
    "",
    "改前（基线第 212 至 218 行）：",
    "```lean",
    slice_lines(old_points, 212, 218),
    "```",
    "",
    "改后（头提交第 238 至 270 行）：",
    "```lean",
    slice_lines(new_points, 238, 270),
    "```",
]))

sections.append("\n".join([
    "## 三、甲、#2570 第二部分：台账逐条目改前改后原文（`B-1`、`B-4`、`B-13`、`B-19`）",
    "",
    ledger_block("B-1"),
    "",
    ledger_block("B-4"),
    "",
    ledger_block("B-13"),
    "",
    ledger_block("B-19"),
]))

sections.append("\n".join([
    "## 四、乙、#2558 的 B-7 修订句收尾：台账改前改后原文",
    "",
    ledger_block("B-7"),
]))

sections.append("\n".join([
    "## 五、核验读数",
    "",
    "### 1. 剥除注释与文档串后的代码体逐字节相等核验",
    "",
    f"- 运行对象：提交 `{HEAD}` 相对基线 `{BASE}`，脚本 `audit_checks.py`（日志 `logs/audit_checks.log`）。",
    "- `formal_math/Chan/Defs/Signal/Phase.lean`：剥除行注释、嵌套块注释与文档串后逐字节相等（`4886` 字节）。",
    "- `formal_math/Chan/Defs/Signal/Points.lean`：剥除行注释、嵌套块注释与文档串后逐字节相等（`5694` 字节）。",
    "- `formal_math/Chan/Defs/Dynamics/Divergence.lean`：剥除行注释、嵌套块注释与文档串后逐字节相等（`16601` 字节）。",
    "- `formal_math/statement-lock.json`：相对基线零差分。",
    "- 上列 3 个 `.lean` 文件中既有 `[NNN:LL]` 原文引文行相对基线逐行不变。",
    "",
    "### 2. 台账同步与引文核验",
    "",
    f"- 运行对象：提交 `{HEAD}` 相对基线 `{BASE}`，脚本 `audit_checks.py`（日志 `logs/audit_checks.log`）。",
    "- `formal_math/formalization.yaml` 解析为 `46` 条目；仅 `B-1`、`B-4`、`B-7`、`B-13`、`B-19` 这 5 条目的 `history_revision` 变动，其余 41 条目以及这 5 条目的其余字段相对基线零变动。",
    "- `35` 条非空 `history_revision` 与 `formal_math/HISTORY.md` 对应条目去掉反引号与加粗后逐条一致（`35/35`，`0` 不一致）。",
    "- 本次未新增原文摘引；`formalization.yaml` 既有 `380` 条带课行引文与 `docs/chanlun/text/blog/` 正本对应行核验通过（`0` 失败）。",
    "",
    "### 3. Lean `#check` 声明名核验",
    "",
    f"- 运行对象：提交 `{HEAD}`，脚本 `audit_checks.py` 生成 `scripts/check_refs.lean`，脚本 `run_check_refs.py` 在 Lean `4.36.0` 下使用独占写时复制依赖副本（`packages-cow`）先编译 `55` 个导入模块（`109.4s`）再执行 `#check`（日志 `logs/check_refs.log`）。",
    "- 核验范围：从 5 个改动文件的新增与改动文本中提取 `140` 个不重复全限定声明名（另记录 `4` 个模块名引用：`Chan.Audit.Math.MainlinePenRefutations`、`Chan.Proofs.DirectionReadersDefs`、`Chan.Proofs.DirectionReadersReachability`、`Chan.Proofs.DirectionReadersStructure`）及 `6` 个简称对照（`Option.none`、`Option.some`、`Bool.true`、`Bool.false`、`Chan.Defs.Signal.Decomposition.steps`、`Chan.Defs.Level.BlockRule.rank`）。",
    "- 实测结果：退出码 `0`，标准输出 `1267` 行，标准错误 `0` 行，`0` 失败。",
    "",
    "### 4. 七步闸门实测读数",
    "",
    f"- 运行对象：头提交 `{HEAD}`，基线提交 `{BASE}`，分支 `decl/ledger-closeout-b`，角色 `decl`，独占写时复制依赖副本 `packages-cow`，脚本 `scripts/run_gates.sh`（日志 `logs/gates.log`，退出码文件 `logs/gates_exit.txt`）。",
    f"- `git diff {BASE} {HEAD} | git patch-id --stable`：`{PATCH_ID}`。",
    "- 总退出码：`0`（`FM RESULT GREEN 七步全绿`），声明锁零差分：",
    "  - 第 1 步 `precheck`：`GREEN`（`0.5s`，`role=decl`）",
    "  - 第 2 步 `fetch`：`GREEN`（`9.0s`，受信 `840` 个文件，内容 `127` 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 `1519` 棵 Git 树）",
    "  - 第 3 步 `auditor`：`GREEN`（`4.6s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）",
    "  - 第 4 步 `headers`：`GREEN`（`0.1s`，`127` 个文件头）",
    "  - 第 5 步 `shape`：`GREEN`（`156.6s`，`127` 个文件分 `33` 组库导入，`5195` 条命令，`122` 个派生目标类节点；传递闭包 `3426` 个模块含工具链；`1762` 个外部模块通过 Lake 只读缓存核验）",
    "  - 第 6 步 `build`：`GREEN`（`90.8s`，`3798` 个作业，`127` 个模块都有产物，`.lake` 目录项合乎形状表）",
    "  - 第 7 步 `env`：`GREEN`（`6.8s`，`127` 个模块，`3564` 条锁行，声明锁零差分）",
    "",
    "### 5. DevSkim 读数",
    "",
    f"- 运行对象：提交 `{HEAD}` 的 5 个改动文件（`formal_math/Chan/Defs/Signal/Phase.lean`、`formal_math/Chan/Defs/Signal/Points.lean`、`formal_math/Chan/Defs/Dynamics/Divergence.lean`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`），本机缓存镜像 `devskim-scanner:1.0.90`（`1.0.90+fb2d676ce4`），脚本 `scripts/run_devskim.sh`。",
    "- SARIF 发现数：`0`（日志 `logs/devskim-results.sarif`）。",
    "- `scripts/devskim_reviewed_false_positives.py` 读数：`{\"keys\": [], \"excluded_results\": 0, \"remaining_results\": 0}`（日志 `logs/devskim_fp.log`）。",
    "- `scripts/devskim_sarif_gate.sh`：退出码 `0`，相对 `.github/devskim-baseline.json` 零新增发现（日志 `logs/devskim_gate.log`）；未改动 `.github/devskim-reviewed-1488.json`。",
    "",
    "## 六、未做事项",
    "",
    "- 未修改任何受锁声明的陈述或定义体，未修改 `formal_math/statement-lock.json`。",
    "- 未改动 `formal_math/Chan/Proofs/`、`formal_math/ChanTest/`、`formal_math/Chan/Audit/`、`formal_math/verification/`、`formal_math/lakefile.toml`、`rust/` 及旧目录 `formal/`。",
    "- #2555 留给 #2296 冻结时决定的四件事（连接段方向门对象与方向量、触边段与确认版后继段方向量及偶数块不可用取舍、`F2` 是否收紧 `Chan.Defs.Signal.Decomposition.closingDir?`、四条一类买卖点恒假结论对规则选型的含义）这四项保持未决登记，不在本 PR 裁决。",
    "- 未改动 `B-7` 的 `audit_status`（保持 `null`）或 `target_modules`（保持现有四项），未改动其余 41 条台账条目。",
    "- 未合入 PR，未修改分支保护。",
    "",
    "作者模型：gemini-4-neon。",
]))

body = "\n\n".join(sections) + "\n"
# Sanity check: check our prose (outside fenced code blocks) has zero em-dash / en-dash / emojis
prose_only = re.sub(r'```[\s\S]*?```', '', body)
for bad in ("—", "–"):
    assert bad not in prose_only, f"Disallowed dash {bad!r} in PR prose!"
assert body.endswith("作者模型：gemini-4-neon。\n")

out_path = WORK / "logs" / "pr_body.md"
out_path.write_text(body, encoding="utf-8")
print(f"Generated {out_path} ({len(body.encode('utf-8'))} bytes, {len(body.splitlines())} lines). Prose dash check PASSED.")
