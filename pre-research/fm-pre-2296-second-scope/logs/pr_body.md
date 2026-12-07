Refs #2296
Refs #2597

本 PR 以 `decl` 角色落实 #2597 结论第一节与主控附记，将现行二类买卖点入口的覆盖域限定写入 `formal_math/Chan/Defs/Signal/Points.lean` 中 `Chan.Defs.Signal.secondStrength?`、`Chan.Defs.Signal.isSecondBuy`、`Chan.Defs.Signal.isSecondSell` 的文档串，以及 `formal_math/formalization.yaml`、`formal_math/HISTORY.md` 的台账 B-10，并核验台账 B-13 保持不改。本次仅改动上述三份文件的文档串与台账 B-10 修订句，不改动任何声明的陈述、定义体、原有引文行与四个状态字段（`disposition`、`delivery_state`、`audit_status`、`target_audit_status`），`formal_math/statement-lock.json` 零差分。

## 依据来源

- #2597 结论：分支 `wip/fm-pre-research-mirror` 提交 `3643c743770d1a4179824ebad5ba48d45c6efd75` 的 `pre-research/fm-pre-concl-2597/FINAL.md` 第一节（票面同文见 https://github.com/Newchanlun/NewChanlun/issues/2597#issuecomment-7486101150 ）；主控附记见 https://github.com/Newchanlun/NewChanlun/issues/2597#issuecomment-7486127916 。
- #2597 独审报告：分支 `wip/fm-pre-research-mirror` 提交 `221bac0dc6ce93514daeecfd2c369ab62665fdee` 的 `pre-research/fm-pre-2597-audit/AUDIT.md` 第一节、第六节、第七节。
- 主干定义体与台账：`formal_math/Chan/Defs/Signal/Points.lean`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`。

## 改动清单

### 1. `Chan.Defs.Signal.secondStrength?` 文档串

- 位置：`formal_math/Chan/Defs/Signal/Points.lean`，改前第 130 至 137 行，改后第 130 至 138 行（在第 132 行之后新增第 133 行；原有第 130 至 132 行与五条引文行不变）。
- 依据：`pre-research/fm-pre-concl-2597/FINAL.md` 第 13 行冻结表述（逐字采用，仅将 `secondStrength?` 写为全限定名 `Chan.Defs.Signal.secondStrength?`）；并与 `Points.lean` 改后第 139 至 152 行定义体逐项对照：第 139 至 140 行接收分解 `d` 与力度判定 `judge`，第 141 行检验 `cut < 3` 与 `!(firstPoint d judge side (cut-2))`（本级同侧一类点为假返回 `none`），第 142 行检验 `phaseAt d cut != some .transition`（仍属中阴），第 143 至 147 行读取 `d.steps[cut-2]?`、`d.steps[cut-1]?`、`d.prices? (cut-3)`、`d.prices? (cut-1)` 与 `d.recent 0 (cut-2)`（反弹、回试、锚点与回试价格、原末枢可读），第 148 行检验 `rebound.dir != side || test.dir != side.flip`（反弹与回试方向相合），第 149 至 152 行按回试与原末枢、锚点的价格关系分出 `.strongest`、`.intermediate`、`.weak`。

改前（第 130 至 137 行）：

```text
/-- 版本四：一类点后的两段依次反弹、回试。强弱取实际终点；二三合一要求回试全段严格越过原中枢边界，单点相触不计。
一类点切点 `cut-2 = origin` 处的中阴门由 `firstPoint` 的 `Finished` 认证约束；
本函数另查二类点的切点 `cut` 是否仍在中阴。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。
[057:40] 如果那7当成是第一类买点，那么9就是第二类买点了，这符合次级别上，次级别下，不创新低或盘整背驰的定义，对比一下2点和9点，一卖一买，都是第二类的。
[101:28] 第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点，也就是第二、三类买点合一了，这是最强的走势，这情况，一般都对应V型反转的快速回升，是最有力度的。
[101:32] 第二类买点跌破第一类买点，也就是第二类买点比第一类买点低，这是完全可以的，这里一般都构成盘整背驰
[101:38] 这种情况下，第一、二、三买点，是依次向上，一个比一个高。 -/
```

改后（第 130 至 138 行，仅新增第 133 行）：

```text
/-- 版本四：一类点后的两段依次反弹、回试。强弱取实际终点；二三合一要求回试全段严格越过原中枢边界，单点相触不计。
一类点切点 `cut-2 = origin` 处的中阴门由 `firstPoint` 的 `Finished` 认证约束；
本函数另查二类点的切点 `cut` 是否仍在中阴。
现行 `Chan.Defs.Signal.secondStrength?` 及其买卖布尔投影只表达版本四在已有本级一类点之后的回试：给定分解和力度判定，锚点是二类切点前两段处的本级一类点；在仍属中阴、反弹与回试方向相合且所需价格与原末枢可读时，按回试与原末枢、锚点的价格关系分级。本级一类点为假时，该入口返回空。此空值不表示该级别没有二类买卖机会。第 53 课明确小转大可以没有本级一类点而仍有二类点。无本级一类点时采用何种锚、何时确认以及在何种级别和观察起点上分级，本次不作为唯一完整定义冻结。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。
[057:40] 如果那7当成是第一类买点，那么9就是第二类买点了，这符合次级别上，次级别下，不创新低或盘整背驰的定义，对比一下2点和9点，一卖一买，都是第二类的。
[101:28] 第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点，也就是第二、三类买点合一了，这是最强的走势，这情况，一般都对应V型反转的快速回升，是最有力度的。
[101:32] 第二类买点跌破第一类买点，也就是第二类买点比第一类买点低，这是完全可以的，这里一般都构成盘整背驰
[101:38] 这种情况下，第一、二、三买点，是依次向上，一个比一个高。 -/
```

### 2. `Chan.Defs.Signal.isSecondBuy` 文档串

- 位置：`formal_math/Chan/Defs/Signal/Points.lean`，改前第 153 至 154 行，改后第 154 至 156 行（新增第 155 行；原有首行与 `[101:22]` 引文行不变）。
- 依据：`pre-research/fm-pre-concl-2597/FINAL.md` 第 13 行、第 15 行；`Points.lean` 改后第 157 至 159 行定义体 `(secondStrength? d judge .up cut).isSome`。

改前（第 153 至 154 行）：

```text
/-- 中阴阶段，一买后次级别上、次级别下的结束点。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。 -/
```

改后（第 154 至 156 行，仅新增第 155 行）：

```text
/-- 中阴阶段，一买后次级别上、次级别下的结束点。
本函数是 `Chan.Defs.Signal.secondStrength?` 在买侧（`Chan.Defs.Alt.Dir.up`）的布尔投影，覆盖域同 `Chan.Defs.Signal.secondStrength?` 文档串所述，为假不表示该级别没有二类买卖机会。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。 -/
```

### 3. `Chan.Defs.Signal.isSecondSell` 文档串

- 位置：`formal_math/Chan/Defs/Signal/Points.lean`，改前第 159 至 161 行，改后第 161 至 164 行（新增第 162 行；原有首行与两条引文行不变）。
- 依据：`pre-research/fm-pre-concl-2597/FINAL.md` 第 13 行、第 15 行；`Points.lean` 改后第 165 至 167 行定义体 `(secondStrength? d judge .down cut).isSome`。

改前（第 159 至 161 行）：

```text
/-- 二卖使用完全相同的次级别时序，价格比较反序。
[017:66] “缠中说禅买卖点定律一”：任何级别的第二类买卖点都由次级别相应走势的第一类买点构成。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。 -/
```

改后（第 161 至 164 行，仅新增第 162 行）：

```text
/-- 二卖使用完全相同的次级别时序，价格比较反序。
本函数是 `Chan.Defs.Signal.secondStrength?` 在卖侧（`Chan.Defs.Alt.Dir.down`）的布尔投影，覆盖域同 `Chan.Defs.Signal.secondStrength?` 文档串所述，为假不表示该级别没有二类买卖机会。
[017:66] “缠中说禅买卖点定律一”：任何级别的第二类买卖点都由次级别相应走势的第一类买点构成。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。 -/
```

### 4. 台账 B-10（`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 同句）

- 位置：`formal_math/formalization.yaml` 条目 B-10 `history_revision`（第 806 行）；`formal_math/HISTORY.md` 条目 B-10（第 14 行）。B-10 的 `exact_proposition`（第 737 行）、`citations`（第 738 至 798 行）、`literal_lean_defs`（第 799 至 805 行）与四个状态字段（第 733 至 736 行）保持不变；其余 45 个条目不动。
- 依据：`pre-research/fm-pre-concl-2597/FINAL.md` 第 13 行、第 15 行与主控附记（https://github.com/Newchanlun/NewChanlun/issues/2597#issuecomment-7486127916 ）；`pre-research/fm-pre-2597-audit/AUDIT.md` 第六节第 167 行；`Points.lean` 改后第 139 至 167 行定义体。未新增任何博文引文，保留原句对 `052:516`、`013:26`、`086:80` 与 `053:30` 的已有区分。

改前（`formal_math/formalization.yaml` 第 806 行）：

```text
第二类买卖点采第 101 课版本四纯位置定义（允许二买低于一买）并按强弱三分法刻画，与答疑 052:516 不破低点表述及 013:26 女上位第一吻缠绕退出保护 / 086:80 稳妥策略分离；053:30“必然要形成更大级别的中枢”改写为带重叠前提的条件定理。
```

改后（`formal_math/formalization.yaml` 第 806 行；`formal_math/HISTORY.md` 第 14 行保留 `052:516`、`013:26`、`086:80`、`053:30` 四处原有反引号，去掉反引号与加粗后同句）：

```text
主干现行二类点入口 Chan.Defs.Signal.secondStrength? 及其买卖布尔投影 Chan.Defs.Signal.isSecondBuy、Chan.Defs.Signal.isSecondSell 实现的是第 101 课版本四在已有本级一类点之后的回试（允许二买低于一买，按 Chan.Defs.Signal.SecondStrength 强弱三分法刻画）：给定分解和力度判定，锚点是二类切点前两段处的同侧本级一类点（Chan.Defs.Signal.firstPoint），在仍属中阴、反弹与回试方向相合且所需价格与原末枢可读时，按回试与原末枢、锚点的价格关系分级；本级一类点为假时返回空（买卖布尔投影返回假），此空值不表示该级别没有二类买卖机会；没有本级一类点时的二类点（第 53 课明确小转大可以没有本级一类点而仍有二类点）用何种锚、何时确认、在何种级别与观察起点上分级，本次不作为唯一完整定义冻结，候选并列登记见 #2597；上述版本四口径与答疑 052:516 不破低点表述及 013:26 女上位第一吻缠绕退出保护 / 086:80 稳妥策略分离；053:30“必然要形成更大级别的中枢”改写为带重叠前提的条件定理。
```

### 5. 台账 B-13 核验结果（不改）

- 位置：`formal_math/formalization.yaml` 第 978 至 1020 行与 `formal_math/HISTORY.md` 第 17 行。
- 核对事实：`exact_proposition`（第 987 行）与 `citations`（第 999 至 1008 行）已列出 `101:42`、`049:46` 对中阴阶段与中枢震荡阶段的严格区分，以及 `101:40` 对二三买之间震荡买点名称归并宽称的说明；`history_revision`（第 1020 行）与 `HISTORY.md` 第 17 行首句写明主线买卖点谓词族按中阴阶段、中枢震荡阶段、离开阶段分层命名并区分名称归并与结构分类，未将 `Chan.Defs.Signal.secondStrength?` 说成覆盖无本级一类点的二类点，其余句子记录震荡点回归与方向读取登记。据此判断 B-13 已如实保留严格阶段标签与 `101:40` 宽称的区分，且无与本次覆盖域限定冲突的句子，本次不改。

## 作者提交的绑定与读数

- 分支：`decl/2296-second-point-scope`
- 基线提交：`cbad303db76b8496c8764e51ff1494ce2008c9f9`（含已入主干的 #2601 提交 `a4984f9c1204ea7bc6bc12c4c78be0175323e3f0` 与 #2605 提交 `cbad303db76b8496c8764e51ff1494ce2008c9f9`）
- 头提交：`c53ec011704d22115c90d7bd335afb774d189eae`（主体改动提交 `bf48f00fb5a8ebb9ff041d613c82d1b6c18b9f4e` 经合并提交 `c53ec011704d22115c90d7bd335afb774d189eae` 追平主干 `cbad303db76b8496c8764e51ff1494ce2008c9f9`）
- `git diff cbad303db76b8496c8764e51ff1494ce2008c9f9 c53ec011704d22115c90d7bd335afb774d189eae | git patch-id --stable`：`d738f465f9a714f701a07a88bcaf18e4ae915e0c`
- 变更文件（3 个，共 +5 / -2 行）：`formal_math/Chan/Defs/Signal/Points.lean`（+3 / -0）、`formal_math/formalization.yaml`（+1 / -1）、`formal_math/HISTORY.md`（+1 / -1）。
- 以下四组检查都在最终头提交 `c53ec011704d22115c90d7bd335afb774d189eae` 相对基线 `cbad303db76b8496c8764e51ff1494ce2008c9f9` 的独立检出上运行：
  1. 机械核验（`mechanical_check.py`，运行头 `c53ec011704d22115c90d7bd335afb774d189eae`）：`Points.lean` 仅剥除行注释、块注释与文档串后，基线 5745 字节、头提交 5745 字节，逐字节相等（`eq=True`）；进一步删空行并规范化行尾空白后，基线 5694 字节、头提交 5694 字节，逐字节相等（`eq=True`）。`Points.lean` 原有 40 条引文行逐字节未变；`formal_math/statement-lock.json` 零差分；`formal_math/formalization.yaml` 46 个条目中仅 B-10 `history_revision` 改动，B-13 与其余 44 个条目未动，四个状态字段未动，380 条 YAML 引文与 `docs/chanlun/text/blog/` 对应行匹配；基线与头提交上 35 条非空 `history_revision` 与 `formal_math/HISTORY.md` 去掉反引号与加粗后逐条一致（35/35，0 条不一致）；新增与改动文字中破折号、禁止词、装饰性表情符号计数为 0。
  2. Lean 名称核验（`run_lean_checks.sh`，Lean 4.36.0，运行头 `c53ec011704d22115c90d7bd335afb774d189eae`）：对新增与改动文字提取的 7 个全限定名（`Chan.Defs.Alt.Dir.down`、`Chan.Defs.Alt.Dir.up`、`Chan.Defs.Signal.SecondStrength`、`Chan.Defs.Signal.firstPoint`、`Chan.Defs.Signal.isSecondBuy`、`Chan.Defs.Signal.isSecondSell`、`Chan.Defs.Signal.secondStrength?`）与 7 个简称（`secondStrength?`、`isSecondBuy`、`isSecondSell`、`firstPoint`、`SecondStrength`、`Dir.up`、`Dir.down`）逐个 `#check`，退出码 0，0 失败。
  3. DevSkim 复核（`run_devskim.sh`，缓存镜像 `devskim-scanner:1.0.90`，工具版本 `1.0.90+fb2d676ce4`，运行头 `c53ec011704d22115c90d7bd335afb774d189eae`）：扫描三个改动文件，`SARIF findings: 0`，`excluded_results: 0`，`remaining_results: 0`，`devskim_sarif_gate.sh` 结论 `PASS`，未改 `.github/devskim-reviewed-1488.json`。
  4. 七步闸门（`run_gates.sh`，运行 `orb python3 -I formal_math/verification/runner/run.py`，角色 `decl`，基线 `cbad303db76b8496c8764e51ff1494ce2008c9f9`，头提交 `c53ec011704d22115c90d7bd335afb774d189eae`；依赖副本从只读缓存复制到本次独占卷，未向原缓存写入，挂载点 `/var/tmp/fm-pre-2296-second-scope-volume`，文件系统 `ext4`）：总退出码 0，七步读数如下：
     - Step 1 `precheck`：GREEN 0.5s，`role=decl`
     - Step 2 `fetch`：GREEN 2.2s，受信 840 个文件，内容 127 个模块，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
     - Step 3 `auditor`：GREEN 4.7s，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`
     - Step 4 `headers`：GREEN 0.1s，127 个文件头
     - Step 5 `shape`：GREEN 144.1s，127 个文件分 33 组库导入，5195 条命令，122 个派生目标类节点，传递闭包 3426 个模块，1762 个外部模块通过 Lake 只读缓存核验
     - Step 6 `build`：GREEN 94.0s，127 个模块有产物
     - Step 7 `env`：GREEN 5.9s，127 个模块，3564 条锁行，声明锁零差分

作者模型：gemini-4-neon。
