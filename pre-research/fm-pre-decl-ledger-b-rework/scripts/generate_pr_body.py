#!/usr/bin/env python3
"""Generate and self-verify PR #2578 body for rework head d6470042e88f28a383bda67949bc1ccf9c01e28d."""
from pathlib import Path
import re
import subprocess
import yaml

WORK = Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b-rework")
REPO = WORK / "checkout"
BASE = "9e658f8ed2a578e534bd7bb80ae3526a41069411"
R1 = "405150ee0945d1abb09605c6a32bf6f02a71e9d1"
HEAD = "d6470042e88f28a383bda67949bc1ccf9c01e28d"
PATCH_ID = "d8dc19d1bf66eaf5ec42d33f07099f79a75ee734"

def git_show(ref: str, rel: str) -> str:
    return subprocess.check_output(["git", "-C", str(REPO), "show", f"{ref}:{rel}"], text=True)

def slice_lines(ref: str, rel: str, start: int, end: int) -> str:
    lines = git_show(ref, rel).splitlines()
    return "\n".join(lines[start - 1 : end])

def yaml_hr(ref: str, bid: str) -> str:
    data = yaml.safe_load(git_show(ref, "formal_math/formalization.yaml"))
    for it in data:
        if it["id"] == bid:
            return it["history_revision"]
    raise KeyError(bid)

def hist_line(ref: str, bid: str) -> str:
    for line in git_show(ref, "formal_math/HISTORY.md").splitlines():
        if line.startswith(f"- **{bid}**（"):
            return line
    raise KeyError(bid)

MARKER = "依 #2555 结论与 #2570（PR #2576，合入提交 9e658f8ed2a578e534bd7bb80ae3526a41069411），"

def appended(ref: str, bid: str) -> str:
    s = yaml_hr(ref, bid)
    idx = s.index(MARKER)
    return s[idx:]

b7_old_full = yaml_hr(BASE, "B-7")
b7_new_full = yaml_hr(HEAD, "B-7")
b7_old_sent = "本次只登记这两条字面命题。两条否定已在仓外验证，待独立的 audit PR 入库；B-7 整组仍以笔规则分离为目标，实际审核状态保持为空。"
b7_new_sent = b7_new_full[b7_new_full.index("两条字面命题的否定定理"):b7_new_full.index("依 #2560 与 PR")]

body = f"""Refs #2570
Refs #2558

本 PR（角色 `decl`，基线提交 `{BASE}`，头提交 `{HEAD}`，相对基线 `{BASE}` 的稳定补丁哈希 `{PATCH_ID}`）完成两张票中仅修改文档串与台账的收尾：甲、#2570 第二部分（方向读取现状、耦合与未定点的文档串及台账登记）；乙、#2558 的 B-7 修订句收尾。本次不修改任何受锁声明的陈述或定义体，不修改 `formal_math/statement-lock.json`。

## 一、改动文件清单

相对基线 `{BASE}` 在提交 `{HEAD}` 改动的五个文件：

1. `formal_math/Chan/Defs/Signal/Phase.lean`（`+12 / -1` 行，仅改 `Chan.Defs.Signal.Decomposition` 及字段 `Chan.Defs.Signal.Decomposition.closingDir?` 文档串）
2. `formal_math/Chan/Defs/Signal/Points.lean`（`+55 / -2` 行，仅改 `Chan.Defs.Signal.firstPoint`、`Chan.Defs.Signal.oscillationPoint`、`Chan.Defs.Signal.isConfirmedOscillationBuy`、`Chan.Defs.Signal.isConfirmedOscillationSell` 文档串）
3. `formal_math/Chan/Defs/Dynamics/Divergence.lean`（`+12 / -2` 行，仅改 `Chan.Defs.Dynamics.divJudge` 文档串）
4. `formal_math/formalization.yaml`（`+5 / -5` 行，5 条目的 `history_revision`：`B-1`、`B-4`、`B-7`、`B-13`、`B-19`，其余 41 条目及这 5 条目的其他字段零改动）
5. `formal_math/HISTORY.md`（`+5 / -5` 行，与上列 5 条目同步更新）

## 二、甲、#2570 第二部分：文档串改前改后原文

### 1. `formal_math/Chan/Defs/Signal/Phase.lean`：`Chan.Defs.Signal.Decomposition` 与 `Chan.Defs.Signal.Decomposition.closingDir?`

改前（基线 `{BASE}` 第 58 至 67 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Signal/Phase.lean", 58, 67)}
```

改后（提交 `{HEAD}` 第 58 至 78 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Signal/Phase.lean", 58, 78)}
```

### 2. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.firstPoint`

改前（基线 `{BASE}` 第 59 至 62 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Signal/Points.lean", 59, 62)}
```

改后（提交 `{HEAD}` 第 59 至 72 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Signal/Points.lean", 59, 72)}
```

### 3. `formal_math/Chan/Defs/Dynamics/Divergence.lean`：`Chan.Defs.Dynamics.divJudge`

改前（基线 `{BASE}` 第 205 至 212 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Dynamics/Divergence.lean", 205, 212)}
```

改后（提交 `{HEAD}` 第 205 至 222 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Dynamics/Divergence.lean", 205, 222)}
```

### 4. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.oscillationPoint`

改前（基线 `{BASE}` 第 189 至 192 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Signal/Points.lean", 189, 192)}
```

改后（提交 `{HEAD}` 第 199 至 219 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Signal/Points.lean", 199, 219)}
```

### 5. `formal_math/Chan/Defs/Signal/Points.lean`：`Chan.Defs.Signal.isConfirmedOscillationBuy` 与 `Chan.Defs.Signal.isConfirmedOscillationSell`

改前（基线 `{BASE}` 第 212 至 218 行）：
```lean
{slice_lines(BASE, "formal_math/Chan/Defs/Signal/Points.lean", 212, 218)}
```

改后（提交 `{HEAD}` 第 239 至 271 行）：
```lean
{slice_lines(HEAD, "formal_math/Chan/Defs/Signal/Points.lean", 239, 271)}
```

## 三、甲、#2570 第二部分：台账逐条目改前改后原文（`B-1`、`B-4`、`B-13`、`B-19`）

#### B-1（`formal_math/formalization.yaml` 第 87 行与 `formal_math/HISTORY.md` 第 5 行）

`HISTORY.md` 条目头改前：`- **B-1**（#2323，#2296、#2557 修订）`；改后：`- **B-1**（#2323，#2296、#2557、#2570 修订）`。

改前完整 `history_revision` 原文（`formalization.yaml`，基线 `{BASE}`，原正文末尾不删不改）：
```text
{yaml_hr(BASE, "B-1")}
```

改后末尾追加原文（`formalization.yaml` 与 `HISTORY.md` 同句，提交 `{HEAD}`；完整改后 `history_revision` 即上列改前完整原文末尾直接拼接本段，前文逐字不变）：
```text
{appended(HEAD, "B-1")}
```

#### B-4（`formal_math/formalization.yaml` 第 279 行与 `formal_math/HISTORY.md` 第 8 行）

`HISTORY.md` 条目头改前：`- **B-4**（#2323，#2296 修订）`；改后：`- **B-4**（#2323，#2296、#2570 修订）`。

改前完整 `history_revision` 原文（`formalization.yaml`，基线 `{BASE}`，原正文末尾不删不改）：
```text
{yaml_hr(BASE, "B-4")}
```

改后末尾追加原文（`formalization.yaml` 与 `HISTORY.md` 同句，提交 `{HEAD}`；完整改后 `history_revision` 即上列改前完整原文末尾直接拼接本段，前文逐字不变）：
```text
{appended(HEAD, "B-4")}
```

#### B-13（`formal_math/formalization.yaml` 第 1020 行与 `formal_math/HISTORY.md` 第 17 行）

`HISTORY.md` 条目头改前：`- **B-13**（#2323，#2557 修订）`；改后：`- **B-13**（#2323，#2557、#2570 修订）`。

改前完整 `history_revision` 原文（`formalization.yaml`，基线 `{BASE}`，原正文末尾不删不改）：
```text
{yaml_hr(BASE, "B-13")}
```

改后末尾追加原文（`formalization.yaml` 与 `HISTORY.md` 同句，提交 `{HEAD}`；完整改后 `history_revision` 即上列改前完整原文末尾直接拼接本段，前文逐字不变）：
```text
{appended(HEAD, "B-13")}
```

#### B-19（`formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行）

`HISTORY.md` 条目头改前：`- **B-19**（#2323，#2557 修订）`；改后：`- **B-19**（#2323，#2557、#2570 修订）`。

改前完整 `history_revision` 原文（`formalization.yaml`，基线 `{BASE}`，原正文末尾不删不改）：
```text
{yaml_hr(BASE, "B-19")}
```

改后末尾追加原文（`formalization.yaml` 与 `HISTORY.md` 同句，提交 `{HEAD}`；完整改后 `history_revision` 即上列改前完整原文末尾直接拼接本段，前文逐字不变）：
```text
{appended(HEAD, "B-19")}
```

## 四、乙、#2558 的 B-7 修订句收尾：台账改前改后原文

#### B-7（`formal_math/formalization.yaml` 第 548 行与 `formal_math/HISTORY.md` 第 11 行）

改动句改前原文（`formalization.yaml` 与 `HISTORY.md` 同句，基线 `{BASE}`）：
```text
{b7_old_sent}
```

改动句改后原文（`formalization.yaml` 与 `HISTORY.md` 同句，提交 `{HEAD}`）：
```text
{b7_new_sent}
```

完整条目改前原文（`HISTORY.md`，基线 `{BASE}`）：
```text
{hist_line(BASE, "B-7")}
```

完整条目改后原文（`HISTORY.md`，提交 `{HEAD}`）：
```text
{hist_line(HEAD, "B-7")}
```

`formalization.yaml` 中 `B-7` 的 `history_revision` 去掉反引号与加粗后与上列 `HISTORY.md` 改前、改后正文逐字一致；`audit_status` 仍为 `null`，`target_modules` 仍为 `["Chan.Defs.Pen", "Chan.Audit.Literal.PenAndSegment", "Chan.Audit.Literal.MainlinePen", "#2323"]`。对照仓内 `B-2`、`B-3`、`B-9`、`B-23`、`B-36`、`B-38`、`B-42` 七条已否证条目：这七项的目标模块均保留各自的定义模块；就审核模块而言，均列 `Chan.Audit.Literal.*`，均未列 `Chan.Audit.Math.*`。B-7 因此保留原四项，否定定理登记在修订句，`audit_status` 保持空。

## 五、提交 `{HEAD}` 的核验读数

本节所列机械检查（含两套字节核验与台账同步引文核验）、Lean `#check` 声明名核验、七步闸门与 DevSkim 四组读数，均在提交 `{HEAD}` 建成后、基于提交 `{HEAD}` 与基线 `{BASE}` 运行取得（非提交前工作树读数）。

### 1. 剥除注释与文档串后的两套字节核验

- 运行对象：提交 `{HEAD}` 相对基线 `{BASE}`，脚本 `scripts/mechanical_check.py`（日志 `logs/mechanical_check.log`）。
- 仅剥除行注释、嵌套块注释与文档串（保留空白与空行）：
  - `formal_math/Chan/Defs/Signal/Phase.lean`：基线 `4913` 字节对提交 `{HEAD}` `4916` 字节，差 3 字节（两个前导空格与一个换行，来自给字段 `closingDir?` 新加文档串所占的那一行；源码排版保持正常写法未压成单行）。
  - `formal_math/Chan/Defs/Signal/Points.lean`：基线 `5745` 字节对提交 `{HEAD}` `5745` 字节（相等）。
  - `formal_math/Chan/Defs/Dynamics/Divergence.lean`：基线 `16709` 字节对提交 `{HEAD}` `16709` 字节（相等）。
- 进一步删除空行并规范化行尾空白后：
  - `formal_math/Chan/Defs/Signal/Phase.lean`：基线 `4886` 字节对提交 `{HEAD}` `4886` 字节（逐字节相等）。
  - `formal_math/Chan/Defs/Signal/Points.lean`：基线 `5694` 字节对提交 `{HEAD}` `5694` 字节（逐字节相等）。
  - `formal_math/Chan/Defs/Dynamics/Divergence.lean`：基线 `16601` 字节对提交 `{HEAD}` `16601` 字节（逐字节相等）。
- `formal_math/statement-lock.json`：相对基线 `{BASE}` 零差分。
- 上列 3 个 `.lean` 文件中既有 `[NNN:LL]` 原文引文行相对基线 `{BASE}` 逐行不变（`Phase.lean` 10 行、`Points.lean` 40 行、`Divergence.lean` 62 行）。

### 2. 台账同步与引文核验

- 运行对象：提交 `{HEAD}` 相对基线 `{BASE}`，脚本 `scripts/mechanical_check.py`（日志 `logs/mechanical_check.log`）。
- `formal_math/formalization.yaml` 解析为 `46` 条目；仅 `B-1`、`B-4`、`B-7`、`B-13`、`B-19` 这 5 条目的 `history_revision` 变动（原始 diff 共 10 行），其余 41 条目以及这 5 条目的 `disposition`、`delivery_state`、`audit_status`、`target_audit_status`、`target_modules`、`citations`、`exact_proposition`、`title` 相对基线 `{BASE}` 零变动。
- `35` 条非空 `history_revision` 在基线 `{BASE}` 与提交 `{HEAD}` 上分别与 `formal_math/HISTORY.md` 对应条目去掉反引号与加粗后逐条一致（`35/35`，`0` 不一致）。
- 本次未新增原文摘引；`formalization.yaml` 既有 `380` 条带课行引文与 `docs/chanlun/text/blog/` 正本对应行核验通过（`0` 失败）。

### 3. Lean `#check` 声明名核验

- 运行对象：提交 `{HEAD}`，脚本 `scripts/mechanical_check.py` 生成 `scripts/check_refs.lean`，脚本 `scripts/run_check_refs.py` 在 Lean `4.36.0` 下使用独占写时复制依赖副本（`packages-cow`）先编译本地导入闭包 `55` 个模块（`117.2s`）再执行 `#check`（`6.7s`，日志 `logs/check_refs_run.log`、`logs/check_refs_meta.txt`、`logs/check_refs_stdout.log`、`logs/check_refs_stderr.log`）。
- 核验范围：从提交 `{HEAD}` 相对基线 `{BASE}` 的 5 个改动文件新增与改动文本中提取 `141` 个不重复全限定声明名（另记录 `4` 个仅作模块引用的名称：`Chan.Audit.Math.MainlinePenRefutations`、`Chan.Proofs.DirectionReadersDefs`、`Chan.Proofs.DirectionReadersReachability`、`Chan.Proofs.DirectionReadersStructure`）及 `13` 项简称与投影对照（`Option.none`、`Option.some`、`Bool.true`、`Bool.false`、`d.steps`、`d.steps.length`、`d.steps[i]?.map Seg.dir`、`r.rank`、`z.zZone.hull`、`z.dual`、`u.dir.flip`、`u.priceDir?`、`z.val.items.length`）。
- 实测结果：退出码 `0`，标准输出 `1275` 行，标准错误 `0` 行，`0` 失败。

### 4. 七步闸门实测读数

- 运行对象：头提交 `{HEAD}`，基线提交 `{BASE}`，分支 `decl/ledger-closeout-b`，角色 `decl`，脚本 `scripts/run_gates.sh`（日志 `logs/gates.log`，元数据 `logs/gates_meta.txt`，退出码文件 `logs/gates_exit.txt`）。
- 依赖副本说明：首次在经 Orb 共享卷映射的独占 `packages-cow` 上跑至第 6 步完成 3798 个构建作业后，于构建后缓存复核遇到共享卷视图的 `Fin.olean` 文件身份变更故障（退出码 `2`，原日志保留为 `logs/gates_attempt1_virtiofs_fault.log`）；随后从独占 `packages-cow` 复制到 Orb 原生文件系统 `/var/tmp/fm-pre-decl-ledger-b-rework-pkgs` 从第 1 步重跑，全程七步通过，运行结束后已删除该临时目录。
- `git diff {BASE} {HEAD} | git patch-id --stable`：`{PATCH_ID}`。
- 总退出码：`0`（`FM RESULT GREEN 七步全绿`），声明锁零差分：
  - 第 1 步 `precheck`：`GREEN`（`0.7s`，`role=decl`）
  - 第 2 步 `fetch`：`GREEN`（`2.7s`，受信 `840` 个文件，内容 `127` 个模块，配置取自基线 `{BASE}`，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 `1519` 棵 Git 树）
  - 第 3 步 `auditor`：`GREEN`（`5.3s`，`14` 个作业，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
  - 第 4 步 `headers`：`GREEN`（`0.1s`，`127` 个文件头）
  - 第 5 步 `shape`：`GREEN`（`219.3s`，`127` 个文件分 `33` 组库导入，`5195` 条命令，`122` 个派生目标类节点；传递闭包 `3426` 个模块含工具链；`1762` 个外部模块通过 Lake 只读缓存核验）
  - 第 6 步 `build`：`GREEN`（`186.0s`，`3798` 个作业，`127` 个模块有产物，`.lake` 目录项合乎形状表）
  - 第 7 步 `env`：`GREEN`（`15.2s`，`127` 个模块，`3564` 条锁行，声明锁零差分）

### 5. DevSkim 读数

- 运行对象：经 `git show {HEAD}:<path>` 精确提取的提交 `{HEAD}` 的 5 个改动文件（`formal_math/Chan/Defs/Signal/Phase.lean`、`formal_math/Chan/Defs/Signal/Points.lean`、`formal_math/Chan/Defs/Dynamics/Divergence.lean`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`），本机缓存镜像 `devskim-scanner:1.0.90`（`1.0.90+fb2d676ce4`，`--pull=never`），脚本 `scripts/run_devskim.sh`（元数据 `logs/devskim_meta.txt`）。
- SARIF 发现数：`0`（日志 `logs/devskim-results.sarif`）。
- `scripts/devskim_reviewed_false_positives.py` 读数：`{{"keys": [], "excluded_results": 0, "remaining_results": 0}}`（日志 `logs/devskim_fp.log`）。
- `scripts/devskim_sarif_gate.sh`：退出码 `0`，相对 `.github/devskim-baseline.json` 零新增发现（日志 `logs/devskim_gate.log`）；未改动 `.github/devskim-reviewed-1488.json`。

## 六、未做事项

- 未修改任何受锁声明的陈述或定义体，未修改 `formal_math/statement-lock.json`。
- 未改动 `formal_math/Chan/Proofs/`、`formal_math/ChanTest/`、`formal_math/Chan/Audit/`、`formal_math/verification/`、`formal_math/lakefile.toml`、`rust/` 及旧目录 `formal/`。
- #2555 留给 #2296 冻结时决定的四件事（连接段方向门对象与方向量、触边段与确认版后继段方向量及偶数块不可用取舍、`F2` 是否收紧 `Chan.Defs.Signal.Decomposition.closingDir?`、四条一类买卖点恒假结论对规则选型的含义）这四项保持未决登记，不在本 PR 裁决。
- 未改动 `B-7` 的 `audit_status`（保持 `null`）或 `target_modules`（保持现有四项），未改动其余 41 条台账条目。
- 未修改分支保护。

## 七、第一轮核验与返修

### 1. 第一轮绑定与裁定

- 第一轮核验对象：头提交 `{R1}`，基线 `{BASE}`，裁定为 `BLOCK`（记录见镜像分支 `wip/fm-pre-research-mirror` 提交 `8c417f9c45430021af67774565c8114961009b11` 的 `pre-research/fm-pre-verify-2578-r1/`）。
- 第一轮作者读数归属订正（回应第 9 项）：在提交 `{R1}` 上，机械检查、名称检查和 DevSkim 的作者读数来自提交前的工作树。名称驱动输出 1267 行；独审在绑定头 `{R1}` 复算得到相同输出，DevSkim 仍零发现。55 个模块是本地导入闭包；109.4 秒是作者正文所报，所附名称日志未保存该计时。七步读数另取自明确绑定头 `{R1}`、基 `{BASE}` 的 `gates.log`。本轮返修在提交 `{HEAD}` 建成后重跑了机械检查、名称检查、七步闸门与 DevSkim 四组读数，结果已列于第五节。

### 2. 九个阻塞项与两条备注逐项处理

1. **阻塞项 1（偶数块起收反向补塔来源）**：`formal_math/Chan/Defs/Dynamics/Divergence.lean` 提交 `{R1}` 第 206 至 207 行（提交 `{HEAD}` 第 206 至 208 行）。
   - 改前：``取离开段收笔方向 `d.closingDir? j`：深度 0 恒等于 `Seg.dir`，深度 ≥ 1 时偶数块的`` / ``收笔方向与起笔方向相反。与 M15 `firstPoint` 的收笔方向门一致：`isFirstBuy` 判底背驰。``
   - 改后：``取离开段收笔方向 `d.closingDir? j`。深度 0 的有效段上，收笔等于起笔。正深度从采用`` / `` `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的塔成功提取时，有效段对应的底层块长为偶数才有收笔与起笔反向结论；`` / ``对直接构造的正深度分解不作此断言。与 M15 `firstPoint` 的收笔方向门一致：`isFirstBuy` 判底背驰。``
2. **阻塞项 2（区分连接段下标 `i` 与离开段下标 `j`）**：
   - `formal_math/Chan/Defs/Signal/Points.lean` 提交 `{R1}` 第 63 至 64 行（提交 `{HEAD}` 第 63 至 65 行）：
     - 改前：``连接段的方向门在末两枢之间逐段读起笔方向 `Chan.Defs.Alt.Seg.dir`，而主干 `Chan.Defs.Dynamics.divJudge` `` / ``的力度比较使用两枢之间的整段连接窗、与传入的段下标无关（规格见 `Chan.Defs.Dynamics.DivJudgeIndepOfIndex`）。``
     - 改后：``连接段方向门逐段读取连接段起笔方向 `Chan.Defs.Alt.Seg.dir`；主干 `Chan.Defs.Dynamics.divJudge` `` / ``用整个连接窗比较力度，不依赖传入的连接段下标 `i`，仍依赖离开段下标 `j` `` / ``（规格见 `Chan.Defs.Dynamics.DivJudgeIndepOfIndex`）。``
   - `formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行（B-19 第 2 款）：
     - 改前：`连接段现状为 Chan.Defs.Signal.firstPoint 逐段读起笔方向 Chan.Defs.Alt.Seg.dir、而 Chan.Defs.Dynamics.divJudge 比较两枢之间整段连接窗且与传入段下标无关（规格见 Chan.Defs.Dynamics.DivJudgeIndepOfIndex）；`
     - 改后：`连接段现状为 Chan.Defs.Signal.firstPoint 的方向门逐段读取连接段起笔（Chan.Defs.Alt.Seg.dir）；主干 Chan.Defs.Dynamics.divJudge 用整个连接窗比较力度，不依赖传入的连接段下标 i，仍依赖离开段下标 j（规格见 Chan.Defs.Dynamics.DivJudgeIndepOfIndex）；`
3. **阻塞项 3（后继方向门补同侧信号为真前提，震荡点与一类点分写）**：
   - `formal_math/Chan/Defs/Signal/Points.lean` 提交 `{R1}` 第 210 至 211 行（提交 `{HEAD}` 第 210 至 212 行）：
     - 改前：`反过来，触边段改读收笔且存在后继段时该门自动为真，见` / `` `Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation`）。``
     - 改后：``在上述正深度成功提取的分解上，若 `0 < cut < d.steps.length`，且改读收笔后的同侧在线震荡点`` / ``（`Chan.Proofs.DirectionReadersDefs.oscillationPoint_close`）为真，则该侧的后继起笔方向门自动为真；`` / ``此结论不要求偶数块（见 `Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation`）。``
   - `formal_math/formalization.yaml` 第 1020 行与 `formal_math/HISTORY.md` 第 17 行（B-13 第 2 款）：
     - 改前：`反过来触边段改读收笔且存在后继段时，后继起笔方向门自动为真而不再独立筛选（Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation）；`
     - 改后：`反过来，在上述正深度成功提取的分解上，若 0 < cut < d.steps.length，且改读收笔后的同侧在线震荡点（Chan.Proofs.DirectionReadersDefs.oscillationPoint_close）为真，则该侧的后继起笔方向门自动为真；此结论不要求偶数块（Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation）；`
   - `formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行（B-19 第 1 款）：
     - 改前：`正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 取出的分解在存在后继段时，离开段改读起笔在偶数块上会阻塞后继反弹段起笔方向门（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even），按现行读收笔则保证后继反弹段起笔方向门为真（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound，不保证整套 Chan.Defs.Signal.secondStrength? 成立）；`
     - 改后：`在正深度经 Chan.Defs.Signal.Decomposition.ofTowerStage? 由采用 Chan.Defs.Level.CoarseDirPolicy.firstSegment 的 Chan.Defs.Level.LevelTower 成功提取的分解上，当 0 < cut < d.steps.length 时，任取连接读取器和力度判定：若离开读起笔的一类点在该侧、该切点为真且离开块为偶数（起收不同），则同侧后继起笔门为假（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even）；若离开读收笔的一类点在该侧、该切点为真，则该门为真（Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound），不保证整套二类点（Chan.Defs.Signal.secondStrength?）成立；`
4. **阻塞项 4（补全镜像等变充分假设）**：
   - `formal_math/formalization.yaml` 第 1020 行与 `formal_math/HISTORY.md` 第 17 行（B-13 第 1 款）：
     - 改前：`镜像等变见 Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror（以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）；`
     - 改后：`在满足 Chan.Proofs.DirectionReadersStructure.IsDualDecomp d d' 的成对镜像分解上，触边读取器满足 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 足以推出震荡点在同一切点换侧后等变（Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror）；`
   - `formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行（B-19 第 2 款）：
     - 改前：`镜像等变见 Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror、Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror（均以读取器镜像等变 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv 为充分假设）与 Chan.Proofs.DirectionReadersStructure.c9_mirror（固定读法，无读取器等变前提）；`
     - 改后：`在满足 Chan.Proofs.DirectionReadersStructure.IsDualDecomp d d' 的成对镜像分解上，设两侧力度对所有 z,i,k 满足 jD d' z.dual i k = jP d z i k，逐段一类点另取离开与连接读取器均满足 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv（Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror），C8 只取离开读取器满足 Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv（Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror），这些是充分假设；C9 固定离开收笔与整窗净向，对 P : Type 无读取器等变前提，仍有上述分解与力度前提（Chan.Proofs.DirectionReadersStructure.c9_mirror）；`
5. **阻塞项 5（B-4 奇数块见证对象与四个下界条件）**：`formal_math/formalization.yaml` 第 279 行与 `formal_math/HISTORY.md` 第 8 行（B-4 第 2、3 款）。
   - 第 2 款改前：`规范塔深度 1 分解见证见 ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open 与 ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open`
   - 第 2 款改后：`两座具体规范塔的第一层均有奇数块起收同向，三段块净价无向，五段块净价反向，分别见 ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open 与 ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open`
   - 第 3 款改前：`以及深度 1 且首行相邻切点间距至少为 3（Chan.Proofs.DirectionReadersStructure.RowMin）下的四个底层段数下界（Chan.Proofs.DirectionReadersStructure.min_base_len_block_three、Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block、Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine、Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close；4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close）。`
   - 第 3 款改后：`以及四个底层段数下界：从首段方向策略（Chan.Defs.Level.CoarseDirPolicy.firstSegment）塔经 Chan.Defs.Signal.Decomposition.ofTowerStage? 在深度 1 成功提取，且首行相邻切点间距至少为 3（Chan.Proofs.DirectionReadersStructure.RowMin）时，有有效粗段则底层至少 3 段（Chan.Proofs.DirectionReadersStructure.min_base_len_block_three）；有效粗段起收不同则至少 4 段（Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block）；任一读取器在指定侧与切点判出在线震荡点则至少 9 段（Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine）；若 3 ≤ cut ≤ d.steps.length 且第 cut - 1 段起收不同，则至少 10 段（Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close）；两座具体规范塔第一层的 4 段块见证见 ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct 与 ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close。`
6. **阻塞项 6（回归、组合表与真实帧一买真值分写）**：
   - `formal_math/formalization.yaml` 第 1020 行与 `formal_math/HISTORY.md` 第 17 行（B-13 第 3 款）：
     - 改前：`（3）主干五族块规则在规范塔深度 1 分解上的逐规则翻转见证与回归：...、3x3 布尔矩阵 ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids，以及数字化回归 ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree 与 ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree（数字是构造选择，不是原文实例的复算，反侧全假核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；`
     - 改后：`（3）五族规则的翻转见证取具体规范塔的深度 1 分解：...，以及 3×3 读法组合表，每格依次记录在线买点与确认买点两个布尔值（ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids）。另列两项数字化回归：ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree 用手构深度 0 分解，ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree 用规范塔的深度 1 分解（数字是构造选择，不是原文实例的复算，反侧七项全假核验见 ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases）；`
   - `formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行（B-19 第 3 款）：
     - 改前：`同一历史绑定 Chan.Defs.Dynamics.DivFrame 并接主干真实 Chan.Defs.Dynamics.divJudge 的见证见 ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t（33 段默认档：起笔为假，收笔、净价、C8 与 C9 为真）、ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t（49 段默认档：起笔、净价、C8 与 C9 为真，收笔为假）以及 ChanTest.Fm2555JoinedFrameWitnesses.verified_t 与 ChanTest.Fm2555JoinedFrameWitnesses.verified_f（79 段第 7、8 组：起笔、净价、C8 与 C9 为真，收笔为假）；`
     - 改后：`在下列绑定 Chan.Defs.Dynamics.DivFrame 并接主干真实 Chan.Defs.Dynamics.divJudge 的同源真实帧上，依次用 C1、C2、C3、C8、C9 判定一买：33 段默认档切点 9 为（假、真、真、真、真）（ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t）；49 段默认档切点 10 为（真、假、真、真、真）（ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t）；79 段第 7、8 组各自切点 9 同为（真、假、真、真、真）（ChanTest.Fm2555JoinedFrameWitnesses.verified_t 与 ChanTest.Fm2555JoinedFrameWitnesses.verified_f）；`
7. **阻塞项 7（注释剥除两套读数分列）**：保持 `formal_math/Chan/Defs/Signal/Phase.lean` 正常排版不动，不在第 76 至 77 行把 `-/` 与字段名挤在同一行；在第五节第 1 款分列两套读数并注明出自提交 `{HEAD}`。
8. **阻塞项 8（B-7 保留 `target_modules` 的理由）**：第四节末段已改为核验原话（七条已否证条目的目标模块保留各自的定义模块，就审核模块而言列 `Chan.Audit.Literal.*`、未列 `Chan.Audit.Math.*`）。
9. **阻塞项 9（读数运行头归属）**：已在第五节更新为提交 `{HEAD}` 提交后的实测读数，并在本节第 1 款注明提交 `{R1}` 上三组旧读数来自提交前工作树。
10. **备注 1（B-1 两处指代消歧）**：`formal_math/formalization.yaml` 第 87 行与 `formal_math/HISTORY.md` 第 5 行。
    - 改前（第 2 款）：`至少两枢时完成块内首对中枢的教义外缘 Chan.Defs.Center.zZone 不严格分离`
    - 改后（第 2 款）：`至少两枢时完成块内首对中枢教义外缘的 hull（即 z.zZone.hull，见 Chan.Defs.Center.zZone）不严格分离`
    - 改前（第 4 款）：`经 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 得到的 4 段前导粗化段，其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于这四个输入段中末段的方向且等于其起笔方向 Chan.Defs.Alt.Seg.dir 的反向。`
    - 改后（第 4 款）：`由 Chan.Defs.Level.BlockRule.coarsen 按 Chan.Defs.Level.CoarseDirPolicy.firstSegment 将 i 至 i + 4 成功粗化所得的粗段 u，其净价方向 Chan.Defs.Alt.Seg.priceDir? 等于 some（这四个输入段中末段的方向），且等于 some u.dir.flip（粗段起笔方向 Chan.Defs.Alt.Seg.dir 的反向）。`
11. **备注 2（PR 正文删去原第 358 行合入状态句）**：第六节末条已由原「`未合入 PR`，未修改分支保护。」改为「未修改分支保护。」。

### 3. 自查另改的句子

逐句对照所引定理签名后，在九个阻塞项与两条备注之外另作以下订正：

1. `formal_math/Chan/Defs/Signal/Points.lean`（提交 `{HEAD}` 第 204 至 209、245 至 246、262 至 263 行）：`oscillationPoint`、`isConfirmedOscillationBuy`、`isConfirmedOscillationSell` 三处文档串把「取出的分解」改为「成功提取的分解」，把「触边块对应底层段数为偶数」明确为「`0 < cut < d.steps.length`、触边段 `cut - 1` 对应底层块长为偶数」，明确「同侧」对应关系，并删去结论中多余的「必」字。
2. `formal_math/Chan/Defs/Dynamics/Divergence.lean`（提交 `{HEAD}` 第 212 至 214 行）：将「与传入的连接段下标无关」改为「不依赖传入的连接段下标 `i`，仍依赖离开段下标 `j`」，与 `Points.lean` 和 B-19 对齐。
3. `formal_math/formalization.yaml` 第 87 行与 `formal_math/HISTORY.md` 第 5 行（B-1 第 3、4 款）：第 3 款 `sameLevel0_open_eq_close` 补写「任意交替基底」与「成功提取」；第 4 款 `searchLead_zigzag_len4_price_eq_close` 补写 `i + 4 ≤ z.val.items.length`，并用 `some` 区分 `Seg.priceDir?` 返回的 `Option Dir` 与 `Seg.dir` 的 `Dir`。
4. `formal_math/formalization.yaml` 第 279 行与 `formal_math/HISTORY.md` 第 8 行（B-4 第 1、2、3 款）：第 1 款 `ofTowerStage?` 补写「成功提取」；第 2 款 `tower_all_seven_agree_on_odd_aligned` 补明「在该有效段为奇数块且净价与起笔同向前提下，七个单段读取器在该段相等」，`tower_seam_alternates` 补明 `i + 1 < d.steps.length`；第 3 款补明 `depth0_openClose_eq_open` 无额外段前提、`depth0_all_seven_agree_of_aligned` 须 `d.steps` 中每段净价方向等于起笔方向、`agreement_exactRow` 须该位置起笔与收笔均有值，并把 `shortest4_all_three_distinct` 与 `shortest4_open_eq_price_ne_close` 明确为「两座具体规范塔第一层的 4 段块见证」。
5. `formal_math/formalization.yaml` 第 1020 行与 `formal_math/HISTORY.md` 第 17 行（B-13 第 1、2、3 款）：第 1 款补明 `firstPoint_oscillation_disjoint` 为同一分解与同一切点上的相位互斥、`oscillation_buy_sell_disjoint` 为同一分解、同一触边读取器与同一切点上的买卖侧互斥；第 2 款补明「成功提取」「`0 < cut < d.steps.length`」「触边段 `cut - 1`」及「同侧」对应关系并去「必」；第 3 款把 `carryNineRule` 的「全部八组参数」改为「八组参数」、把 `extra_negativeCases` 的「反侧全假核验」写明为「反侧七项全假核验」。
6. `formal_math/formalization.yaml` 第 1304 行与 `formal_math/HISTORY.md` 第 23 行（B-19 第 2、3 款）：第 2 款补明 `c9_implies_c8` 与 `c9_eq_c8` 针对同一分解、力度判定、侧别和切点，且 `c9_eq_c8` 要求各完成块存在末两枢且离开收笔有值；补明 `firstPoint_buy_sell_disjoint` 针对同一分解、同一组读取器、同一力度判定与同一切点；第 3 款将 `carryNineRule` 的「全部八组参数」改为「八组参数」，并写明 `extra_negativeCases` 为「反侧八项全假及非规范核验」。

### 4. 主干追平、最终头与绑定汇总

- 主干状态：`git fetch origin main` 核得 `origin/main` 仍为 `{BASE}`，相对第一轮基线未前进，无须合并提交。
- 最终基线：`{BASE}`。
- 最终头：`{HEAD}`。
- `git diff {BASE} {HEAD} | git patch-id --stable`：`{PATCH_ID}`。
- 最终头 `{HEAD}` 四组读数摘要：机械检查 0 失败（含两套字节读数、`35/35` 台账同步、`380/380` 既有引文）；Lean `#check` 退出码 `0`（55 模块构建 `117.2s`，执行 `6.7s`，标准输出 `1275` 行，标准错误 `0` 行，141 个全限定声明名 + 4 个模块名 + 13 项简称与投影）；七步闸门总退出码 `0`（七步耗时依次为 `0.7s`、`2.7s`、`5.3s`、`0.1s`、`219.3s`、`186.0s`、`15.2s`，127 模块，3798 作业，3564 条锁行，声明锁零差分）；DevSkim 退出码 `0`（SARIF `0` 发现，误报剔除 `0`、剩余 `0`，基线门通过）。

作者模型：gemini-4-neon。
"""

# Self-verify generated PR body
out_path = WORK / "logs/pr_body.md"
out_path.write_text(body, encoding="utf-8")

# Verify 10 lean code blocks match git show verbatim
ps = re.findall(r"改(前|后)（(?:基线|提交) `[0-9a-f]{40}` 第 (\d+) 至 (\d+) 行）：\n```lean\n(.*?)\n```", body, re.S)
assert len(ps) == 10, f"Expected 10 lean blocks, got {len(ps)}"
files_order = ["Signal/Phase"] * 2 + ["Signal/Points"] * 2 + ["Dynamics/Divergence"] * 2 + ["Signal/Points"] * 4
for (state, i, j, content), frel in zip(ps, files_order):
    ref = BASE if state == "前" else HEAD
    expected = slice_lines(ref, f"formal_math/Chan/Defs/{frel}.lean", int(i), int(j))
    assert content == expected, f"Lean block mismatch {state} {frel} {i}-{j}"

# Verify no dashes or forbidden expiry words in prose outside code blocks / inline code
prose_parts = re.split(r"```.*?```", body, flags=re.S)
prose = "\n".join(prose_parts)
prose_no_inline = re.sub(r"``.*?``|`[^`]*`", "", prose)
for bad in ("—", "–", "--", "现头", "最新主干", "未合入 PR"):
    assert bad not in prose_no_inline, f"Forbidden token {bad!r} found in PR body prose!"
for bad in ("—", "–"):
    assert bad not in prose, f"Dash {bad!r} found in PR body prose!"

assert len(body) <= 65536, f"PR body exceeds GitHub 65536 char limit: {len(body)}"
assert body.splitlines()[-1] == "作者模型：gemini-4-neon。", f"Bad last line: {body.splitlines()[-1]!r}"
print(f"Generated and verified {out_path} ({len(body)} chars, {len(body.encode('utf-8'))} bytes, {len(body.splitlines())} lines). All 10 code blocks & prose rules passed!")
