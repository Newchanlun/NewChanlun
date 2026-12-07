Refs #2559

## 目的

落实 #2559 要求的三项文档与台账修订，以 `decl` 角色提交。本 PR 仅修改 `formal_math/formalization.yaml`、`formal_math/HISTORY.md` 及 `formal_math/` 下四个 `.lean` 文件的注释与文档串，不改任何 Lean 声明的陈述或定义体，不触及 `formal/`、`rust/`、`formal_math/verification/`、lakefile、`.github/` 或 `scripts/`。

## 改动清单

共修改 6 个文件（`git diff --stat main HEAD`：15 行新增，11 行删除）。

### 一、笔解析器五个已裁定保留边界现象的台账登记

- 选定条目：**B-7**（`formal_math/formalization.yaml:540` 与 `formal_math/HISTORY.md:11`）。对比候选条目：B-7 专门负责成笔规则与带回溯的确定性取笔算法（`Chan.Defs.Base.Pen`），B-36 对应分型边沿站稳确认与成笔分离，B-42 对应原典三处关键笔误，故登记在 B-7 的修订段。
- 依据来源：裁定原文见分支 `origin/evidence/2321-fable-rulings` @ `cafc9adeed14b7e9a11adc1fb861b322f60cf2df` 的 `formal_math/evidence/2321-fable-rulings/RULINGS.md:230`、`:249`、`:629-638` 及 `:478`；独审与核验记录见分支 `wip/fm-pre-research-mirror` @ `a04d281f7fdb58560ea898604c252f7964b91477` 的 `pre-research/fm-pre-close-2321-audit/AUDIT.md`（第 2、8、9、10 项）、`inventory/CloseoutKernelChecks.lean`、`R9Tracking.lean`。
- 登记内容：标明为五项「已裁定保留的边界现象」，列出见证数据名与出处票号 `#2321`（见证定理随 `#2557` 入库，当前不在主干，故不写主干声明名），不写发生频率。五项分别为：
  1. `R-1` 首端滞留（20 根见证数据 `F1`，老笔、取早）：首极性全局极值接不上后续分型时解析器输出零笔，去首分型后余下五项组成的合法四笔备选链满足饱和与不被压过检查，但该备选链不是解析器的实际输出。
  2. `R-2` 尾端滞留（32 根见证数据 `F2`，老笔、取早）：尾端被过近反向极值遮住后解析器输出三笔，其后五项组成的四笔备选链不是解析器的实际输出，且该备选链不通过不被压过检查（未写成不饱和）。
  3. `R-3` 起点极性依赖（16 根 `F3a` 与以五根替换 `F3a` 首根得到的 20 根 `F3b`，老笔、取早）：更换更早一段历史改变首极性并翻转后段取舍，两例后段相同，分别保留两笔与一笔。
  4. `R-4` 破平策略改变笔数（见证数据 `F4`，老笔）：同一输入取早输出一笔、取晚输出两笔，下游不得假设笔数与破平策略无关。
  5. `R-9` 尾端被突破且突破者被解析核放弃时方向仍按回退方向报（23 根输入，开启分型不重合开关、取早）：后续更低底分型严格突破尾端极值但被解析核放弃、栈未改变，`penOnlineState` 仍按回退方向报告状态。
- 台账一致性核验：`formal_math/formalization.yaml` 解析为 46 条；`disposition`、`delivery_state`、`audit_status`、`target_audit_status` 四个状态字段与基线 `74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47` 逐组一致；35 条非空 `history_revision` 与 `formal_math/HISTORY.md` 对应条目去掉反引号和加粗标记后逐条一致（仅 B-7 变更）。

### 二、`formal_math/Chan/Defs/Base/Pen.lean` 预算注释与相关文档串

仅修改注释与文档串，未改动任何代码或声明：

1. `formal_math/Chan/Defs/Base/Pen.lean:141-143`（`penPivots` 文档串）：原句「最后只对在线链作饱和三检和可互换等值破平」改为「最后以 `2n²+1` 为燃料预算对在线链作修补与可互换等值破平（预算充分性为待证义务，见 #2560；燃料耗尽时直接返回当前链）」。
2. `formal_math/Chan/Defs/Base/Pen.lean:250-254`（原 `:249-251`，`saturatePivots` 前注释）：将原先把势能论证写成既成事实的三行注释，改为明确说明 `2n²+1` 的预算充分性是待证义务（见 #2560），带燃料的递归本身会终止，尚缺「实际锚链在该预算内到达不动点」的一般证明，燃料耗尽时函数直接返回当前链；原势能论证保留为「证明思路（未经验证）」。
3. `formal_math/Chan/Defs/Base/Pen.lean:255-256`（原 `:252`，`saturatePivots` 文档串）：原句「反复修补至端点、替换与细分三项均饱和。」改为「在给定燃料预算内反复修补端点、替换与细分三项；遇不动点提前返回，燃料耗尽时直接返回当前链。`2n²+1` 预算对实际锚链到达不动点的充分性为待证义务，见 #2560。」。

### 三、文档串引文修订与全包复核

#### 1. 提取规则与覆盖边界

对 `formal_math/` 下除 `verification/` 与 `Chan/Audit/Literal/` 之外的 78 个 `.lean` 文件（覆盖 `Chan/`、`ChanTest/`、`ChanDyn/`、`ChanChallenge/`、`ChanExplore/` 及顶层 `Chan.lean`、`ChanExplore.lean`），以脚本 `check_quotes.py` 解析 Lean 行注释（`-- ...`）与嵌套块注释及文档串（`/- ... -/`、`/-! ... -/`、`/-- ... -/`），跳过字符串字面量，并按 `docs/agents/doctrine-rules.md` 对照博文正本 `docs/chanlun/text/blog/` 核验：

- 指定引文提取形式：
  1. 行首 `[NNN:L] <引文>` 与 `[NNN:L] 「<引文>」`（允许前导 `--` 或 `/--`，末尾可带 `-/`），归类为一级正文引文；
  2. 行首 `[二级旁证 NNN:L] <引文>` 与 `[二级旁证 NNN:L] 「<引文>」`，归类为二级旁证引文；
  3. 行内 `NNN:L「...」` 或 `NNN:L“...”` 变体（本次扫描命中 0 条）。
- 叙述性课行号引用：匹配 `NNN:L` 与 `docs/chanlun/text/blog/NNN-第X课.md:L`，核对对应课行存在性，并检查同行是否出现中文引号（`「」`、`“”`）以防漏检引号内引文；另外单独扫描了 78 个文件注释中含中文引号或含中文 ASCII 双引号的非指定引文行（中文引号 12 行均为项目概念术语，ASCII 双引号 8 行为 `ChanExplore.lean` 示例代码），未发现隐蔽原典引文。
- 核验四项：（1）课文件与行号有效；（2）引文为正本对应行的连续子串（明示省略号节引核验各段按序连续，本次扫描 0 条）；（3）一级引文落在 `---------↑正文---------` 之前且行首无编者注前缀（`（注：`、`(注：`、`（娇注：`、`(娇注：`、`注：`）；（4）摘引片段不含行内编者注，并对 498 条指定引文中含括号或「娇」字的 11 条去重引文以及正本整行含括号注的 37 处命中作人工目视复核，确认摘引片段未夹带编者注。
- 覆盖不到的形式：未标注课行号且未加引号的意译转述、仅提课号未写行号的背景说明（如「第 79 课上图折线」）、以及若存在未以行号标记引导的跨多行拆断原话（本次已核查 `[NNN:L]` 之后紧跟的非空续行，命中 0 条）。

#### 2. 复核读数与逐条改动（范围：上述 78 个 `.lean` 文件）

- 核查总数：指定引文 498 条（一级正文 480 条，二级旁证 18 条；裸文本 321 条，外层直角引号 177 条；省略号节引 0 条），叙述性课行号引用 16 条（均无引号且目标课行有效）。
- 改前失败数：4 条（均为 `017:40` 跳过了中间的「“一分为二”」，与 PR #2553 修掉的 B-5 同源）。
- 实际修改数：4 条（3 个文件，4 行）。
- 改后重跑结果：指定引文 498 条通过 498 条，叙述性课行号引用 16 条有效 16 条，失败 0 条。
- 未处理清单：无（0 条）。

| 文件与行号 | 课行 | 原文 | 改后 | 正本课行原文（`docs/chanlun/text/blog/017-第17课.md:40`） |
|---|---|---|---|---|
| `formal_math/Chan/Defs/Base/Instance.lean:126` | `017:40` | `这里有一个递归的问题，就是这次级别不能无限下去，就像有些半吊子哲学胡诌什么，而“分”不是无限的，按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。` | `按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。` | `换言之，缠中说禅走势中枢就是至少三个连续次级别走势类型重叠部分所构成。这里有一个递归的问题，就是这次级别不能无限下去，就像有些半吊子哲学胡诌什么“一分为二”，而“分”不是无限的，按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。一般来说，对实际操作，都把这最低的不可分解级别设定为1分钟或5分钟线，当然，也可以设定为1秒种线，但这都没有太大区别。` |
| `formal_math/Chan/Defs/Level/Rule.lean:11` | `017:40` | 同上 | 同上 | 同上 |
| `formal_math/Chan/Defs/Signal/Points.lean:178` | `017:40` | 同上 | 同上 | 同上 |
| `formal_math/Chan/Defs/Signal/Points.lean:184` | `017:40` | 同上 | 同上 | 同上 |

说明：上述四处文档串分别用于说明 `klineOverlapBase` 的最低不可分解级别定义、`Level` 的递归起点不可无限细分、`isPseudoThirdBuy` 与 `isPseudoThirdSell` 在基底不可再分时的类三买与类三卖定义；改摘后的连续原话（同 PR #2553 对 B-5 的改法）保留了「级别之次不可能无限」与「对最后不能分解的级别定义为至少三个该级别单位K线重叠部分」的完整语义，不改变四处文档串原有结论。

## 验证结果

### 七步闸门（`decl` 角色）

在 Mac 的 OrbStack Ubuntu 环境中，使用基线 `74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47` 的受信 `formal_math/verification/runner/run.py`（blob `d369ce6938e0c117e27c57f63c84d4e900feab97`），对头提交 `e6c5043233ea0968d46a50de9fe22a1931dcd698`、分支 `decl/2559-freeze-notes-quotes` 运行完整七步闸门，总退出码 `0`（临时构建目录已在退出时清理）：

1. `precheck`：GREEN（0.5s，`role=decl`）
2. `fetch`：GREEN（4.8s，受信 840 个文件，内容 82 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
3. `auditor`：GREEN（4.7s，构建 14 个作业，`fm_audit` sha256 `f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
4. `headers`：GREEN（0.1s，82 个文件头）
5. `shape`：GREEN（117.1s，82 个文件分 23 组库导入，2796 条命令，115 个派生目标类节点；传递闭包 3423 个模块含工具链；1759 个外部模块通过 Lake 只读缓存核验）
6. `build`：GREEN（47.9s，3702 个作业，82 个模块有产物，`.lake` 目录项合乎形状表）
7. `env`：GREEN（6.5s，82 个模块，3562 条锁行，结果行 `FM RESULT GREEN 七步全绿`）

### 语句锁零差分证据

- `git rev-parse main:formal_math/statement-lock.json` 与 `git rev-parse HEAD:formal_math/statement-lock.json` 均为 `5076ee58c4d48c7c71256adb472b1024365b7d7e`。
- `git diff main HEAD -- formal_math/statement-lock.json` 输出 0 行。
- 七步闸门第 7 步 `env` 核验 82 个模块、3562 条锁行通过。

### DevSkim 扫描结果

使用本机镜像 `devskim-scanner:1.0.90` 对本 PR 改动的 6 个文件按相对路径扫描（`docker run --rm --volume "$TMP:/workspace" --workdir /workspace devskim-scanner:1.0.90 /workspace /workspace/out.sarif ""`），经 `scripts/devskim_reviewed_false_positives.py` 结合 `.github/devskim-reviewed-1488.json` 与 `.github/devskim-baseline.json` 比对：`excluded_results=0`、`remaining_results=0`、`total_keys=0`、`new_keys=0`，退出码 `0`。无新增结果，未修改 `.github/devskim-reviewed-1488.json`。

## 未做事项

- 未改动任何 Lean 声明的陈述、定义体或 `statement-lock.json`。
- 未入库 `R-1`、`R-2`、`R-3`、`R-4`、`R-9` 的见证定理（归 #2557），也未测算发生频率。
- 未证明 `2n²+1` 预算充分性及其他笔解析器不变量（归 #2560）。
- 未复核 `Chan/Audit/Literal/`（已由 PR #2553 覆盖）及 `formal_math/verification/`。
- 未合入本 PR（待远端 CI 检查通过及非作者独立核验后由主控合入）。

作者模型：gemini-4-neon。
