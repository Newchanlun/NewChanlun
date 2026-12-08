# PR #2663 非作者独立验收报告

## 基本信息

- 结论：`独立验收：PASS+NOTES`
- PR 评论：`https://github.com/Newchanlun/NewChanlun/pull/2663#issuecomment-7519827779`
- 仓库：`Newchanlun/NewChanlun`
- PR：`https://github.com/Newchanlun/NewChanlun/pull/2663`
- `verifier`：`gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族`
- `base_branch`：`main`
- `base_sha`：`b39a675e24bd9bbc53292fc1e1b5f6d895dc138f`
- `head_sha`：`6843702b8e7f793cd6d6a1c41b432a9691a4f89a`（开工与复核时 PR 头与任务书一致）
- `patch_id`：`b4f286787143d69e5dadcf400dbe76ce02c3ede1`（与作者侧声明值一致）

## 环境与磁盘基线

开工前磁盘余量（`df -h`）：

- Mac 宿主 `/`（APFS `/System/Volumes/Data`）：总 926Gi，可用 59Gi（已用 94%）
- Mac 宿主 `/Volumes/AgentStorage`：总 931Gi，已用 905Gi，可用 26Gi（98%）
- OrbStack Linux（`ubuntu`，arm64，`/` 即 `/var/tmp`）：总 114G，已用 58G，可用 56G（51%）

隔离与依赖核对：

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未写入、未 `git fetch`、未建 worktree。
- 工作目录建于 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-verify-2663/repo`，以 `git clone --filter=blob:none --no-checkout` 加 `git sparse-checkout set formal_math formal_lab scripts` 检出 `6843702b8e7f793cd6d6a1c41b432a9691a4f89a`。
- 工具链按 `scripts/fm_env.sh` 解析为本机钉选版本：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`。
- 依赖副本由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.3G）整份 `cp -a` 至独占目录 `/var/tmp/fm-pre-2634-verify-2663/repo/formal_math/.lake/packages`，`realpath` 核对通过，副本内唯一符号链接为相对路径 `batteries/docs/README.md -> ../README.md`，无回指金源。全程仅在 `formal_lab` 运行一次 `LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools`（26 秒，1912 jobs 完成，未重编 Mathlib，未触碰金源）。

## 六项阻断清单核查结果

### 1. 越界：未命中（PASS）

- `git --no-pager diff --name-status b39a675e24bd9bbc53292fc1e1b5f6d895dc138f 6843702b8e7f793cd6d6a1c41b432a9691a4f89a` 仅输出 `M	formal_lab/tools/smallmodel/local.json`（退出码 0）。
- `git diff <base> <head> | git patch-id --stable` 产出 `b4f286787143d69e5dadcf400dbe76ce02c3ede1`，与任务书一致。
- 脚本 `scripts/check_scope.py`（退出码 0，日志 `logs/check_scope.log`）逐行比对原始字节与 JSON 对象：基线 78 项，头提交 86 项；前 78 项 JSON 完全相等，前 78 原始行逐字节相同，第 79 行（`CoresOverlap+0`）仅在行尾追加逗号，末尾追加 `Break3Up+0`、`Break3Down+0`、`Break4Up+0`、`Break4Down+0`、`Break5Up+0`、`Break5Down+0`、`BreakW7Up+0`、`BreakW7Down+0` 共 8 项。

### 2. 不是主线定义：未命中（PASS）

- 脚本 `scripts/check_defs_and_backing.lean`（`lake env lean` 退出码 0，日志 `logs/check_defs_and_backing.log`）按 `sm.py` 同款精化方式对 8 项原样精化，并枚举每个定义体内的全部常量。
- `Break3Up+0` 至 `Break5Down+0` 引用的 `Chan.*` 常量仅有 `Chan.Defs.Alt.Dir.{up|down}`、`Chan.Defs.Alt.Seg`、`Chan.Defs.Center`、`Chan.Defs.Center.departureIndex?`、`Chan.Defs.Center.window?`。
- `BreakW7Up+0` 与 `BreakW7Down+0` 仅额外引用 `Chan.Defs.Level.extRun`。
- 非 `Chan.*` 常量仅含 `List.take`、`Option.isSome`、`decide`、匹配拆构与自然数加法，零直接价位或区间端点比较。

### 3. 读出了 span：未命中（PASS）

- 已由 `scripts/check_span_proof.lean`（退出码 0，日志 `logs/check_span_proof.log`）在 Lean 内核中证明 `take_replace_suffix`、`breakN_suffix_independent`、`breakW_suffix_independent`：对任意 `List (Seg P)` 与合法位置，替换 `i + span[1]` 之后的段不改变取值。
- 实测脚本 `scripts/check_span.py` 生成 `scripts/check_span_runner.lean`，经 `lake env lean --run`（退出码 0，耗时 6 分 59 秒，日志 `logs/check_span.log`）在 `zigzag` 空间 5 至 8 段全部 250,564 条序型、每个合法位置 `i` 上，同时测试直接截断 `xs.take (i + hi)`、替换为两组不同的合法共端交替延续、以及丢弃前缀 `xs.drop i` 于位置 0，总计 20,198,556 次核对，三类差异均为 0：
  - `len=5`：562 条序型，10,116 次核对，`trunc_mismatch=0`，`alt_mismatch=0`，`drop_mismatch=0`
  - `len=6`：3,618 条序型，130,248 次核对，`trunc_mismatch=0`，`alt_mismatch=0`，`drop_mismatch=0`
  - `len=7`：26,586 条序型，1,595,160 次核对，`trunc_mismatch=0`，`alt_mismatch=0`，`drop_mismatch=0`
  - `len=8`：219,798 条序型，18,463,032 次核对，`trunc_mismatch=0`，`alt_mismatch=0`，`drop_mismatch=0`

### 4. 说明与求值不符：未命中（PASS）

- 脚本 `scripts/check_semantics.py`（退出码 0，日志 `logs/check_semantics.log`）经 `sm.py table --space zigzag --len <n> --vocab <自定义词汇表>` 对 4 至 7 段全部序型（102 + 562 + 3,618 + 26,586 = 30,868 条序型）让 Lean 求值，并与两份独立纯 Python 实现逐对象比对：
  - 模型 A：按 `formal_math/Chan/Defs/Center/Center.lean` 的 `window?`、`extRun`、`thirdShapeAt`、`firstShapeIndex?`、`thirdAt`、`departureIndex?` 逐项重算；
  - 模型 B：直接按各属性 `note` 与四段/五段/六段/七段价位手工推导。
- 另经 `scripts/check_mine_objects.py`（退出码 0，日志 `logs/check_mine_objects.log`）对 `sm.py mine` 产出的 `objects.tsv` 全部 578,712 个 4 至 7 段新属性格位复核，差异数均为 0。
- 关键覆盖核实：
  - `Break3Up+0` 与 `Break3Down+0` 在 4 至 7 段全部 118,424 个合法对象上恒为假（支持数 0/118,424）。
  - 非零支持数（4 至 7 段合计）：`Break4Up+0` 与 `Break4Down+0` 各 4,358/87,556（len5: 38，len6: 354，len7: 3,966）；`Break5Up+0` 与 `Break5Down+0` 各 2,401/56,790（len6: 173，len7: 2,228）；`BreakW7Up+0` 与 `BreakW7Down+0` 各 3,522/26,586（len7: 3,522）。
  - 镜像对偶：在 4 至 7 段全部 289,356 组对偶对象检查中，上下对偶两项在镜像折线 `p -> max(key) - p` 上严格互换，差异数 0。
  - 关于 PR 正文对 `Break3*` 恒假的论证的独立判断：结论完全成立（对 4 至 7 段全部中枢窗口不截断检验 `thirdShapeAt z d segs z.stop`，命中数为 0）。细节上 PR 正文称「离开段从中枢末段的端点出发，到不了核的另一侧」表述略粗：在 4 至 7 段 `zigzag` 上，`segs[z.stop]` 整段严格位于核单侧（`leavesUp` 或 `leavesDown`）实际出现 23,632 次（当末覆盖段本身已冲出核且下一段反向停在核外时）；真正封死跳空离开段 `k = z.stop` 的是方向交替与共端重叠的联合约束（以向上为例：`thirdBuyEvent` 要求 `back.dir = .down`，在交替折线上迫使 `leave.dir = .up` 且末覆盖段 `prev.dir = .down`，于是 `leave.range.lo = prev.exit = prev.range.lo ≤ core.hi`，与 `leavesUp leave` 即 `core.hi < leave.range.lo` 矛盾）。此外对 `Break3*` 自身，`xs.take (i+4)` 截断后下标 `i+4` 本就不存在，`k = i+3` 的回试段直接缺席，而 `k = i+2` 被时序门 `z.start + 3 ≤ k` 排除。

### 5. 背书不实：未命中（PASS）

- `scripts/check_defs_and_backing.lean`（退出码 0）核实主线环境存在 `Chan.Proofs.InterfaceLaws.departureIndex?_mapEmb`（`formal_math/Chan/Proofs/InterfaceLaws.lean:676`），其完整类型为：
  `∀ {A B} [LinearOrder A] [LinearOrder B] (f : Path.OrderEmb A B) (z : Center A) (d : Dir) (xs : List (Seg A)), (centerMapEmb f z).departureIndex? d (List.map (Seg.mapEmb f) xs) = z.departureIndex? d xs`
  确实陈述了 `departureIndex?` 在严格保序嵌入 `OrderEmb` 下的不变性。
- 8 项用到的全部其余主线及列表定义仅含 `Center.window?`（`window?_mapEmb`，`InterfaceLaws.lean:409`）、`Level.extRun`（`extRun_mapEmb`，`InterfaceLaws.lean:466`）与 `List.take`（`take_map`，`InterfaceLaws.lean:402`），无任何缺少保序不变定理的主线定义。并在同一 Lean 脚本中直接由这四条定理证明了 `breakN_mapEmb` 与 `breakW_mapEmb`，编译通过。

### 6. 弄坏出题与自测：未命中（PASS）

- `python3 -I formal_lab/tools/lab.py admit --check`：退出码 0，输出 `LAB GREEN OK 142`（日志 `logs/lab_admit_check.log`）。
- `python3 -I formal_lab/tools/sm.py selftest`：退出码 0，38 项全部通过，末行 `{"selftest":"通过"}`（日志 `logs/sm_selftest.log`）。
- `python3 -I formal_lab/tools/sm.py mine --len 3..7 --out /var/tmp/fm-pre-2634-verify-2663/mine-out`：退出码 0，产出候选 3,729、等价类 31、规范形 388、基 91（等价式 37、单前件 28、双前件 26），其中 32 条基规则涉及新属性（日志 `logs/sm_mine.log` 与 `logs/analyze_mine.log`）。
- `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-verify-2663/mine-out/Candidates.lean`：退出码 0，零报错（日志 `logs/candidates_lean.log`）。

## 观察（非阻断）

1. **恒假 `Break3*` 的等价类聚合（已知问题，不阻断）**：在 `mine --len 3..7` 的 `always.json` 中 `!Break3Up+0` 与 `!Break3Down+0` 均为恒真；因 `sm_mine.py` 的 `Reduction.equivalences` 未先剔除恒真文字，两者与 `!SeparatedDown+0`、`!SeparatedUp+0`、`!GapDown1+0..3`、`!GapUp1+0..3` 被合入同一等价类（实测 `classes.json` 中共 12 个成员，PR 正文记为 13 个略有偏差），对应修复在 PR #2665。
2. **`BreakW7*` 在 `--len 3..7` 下暂不进入基**：`BreakW7Up+0` 与 `BreakW7Down+0` 的 `span` 为 `[0, 7]`，在 3 至 7 段内只在长度 7 有 3,522 个正例，因不满足 `sm_mine.py` 默认「至少覆盖两个长度」的门槛而未出现在 `--len 3..7` 的 `basis.jsonl` 与 `Candidates.lean` 中，需在 `--len 3..8` 及以上才能进入出题基。在长度 7 位置 0 上实测验证 `BreakW7Up+0` 恰为 `Break4Up+0`、`Break5Up+0` 与六段中枢破坏三者的互斥并（六段破坏贡献 1,515 例）。
3. **三条 3 至 7 段无反例规律的缠论语义评估**（另经 `scripts/check_three_rules.py` 独立核对零反例，日志 `logs/check_three_rules.log`）：
   - `!ExpansionDown+0 → !Break4Down+0`（逆否：`Break4Down+0 → ExpansionDown+0`，支持 2,338）：**有真实结构内容，但带窗口对齐假象**。若四段中枢 `s_0..s_3` 在 `s_3, s_4` 发生向下第三类卖点（`s_3` 触核且下破 `ZD_a`，`s_4` 向上回试且 `s_4.hi < ZD_a`），则紧随的向下段 `s_5` 自动与 `s_3, s_4` 构成公共交 `[max(s_3.lo, s_5.lo), s_4.hi]`，必然在 `[i+3, i+6)` 成第二个三段中枢 `b` 且核严格低于 `a.core`；同时因 `b` 把离开段 `s_3` 当作首段（属 `b.zSegs`），`b.zZone.hull.hi = s_3.hi ≥ ZD_a ≥ a.zZone.hull.lo`，导致 `(a, b)` 必判 `ExpansionDown` 而绝不判 `SeparatedDown`（2,338 例全部落入 `expansionDown`）。数学上揭示了固定三段紧邻切片下「四段枢三卖后必接一个向下扩展三段枢」的必然性；但在缠论走势分解中，下跌趋势的第二个中枢不应把连接离开段 `s_3` 算入后枢，故「必扩展而不分离」部分来自 `ExpansionDown+0` 取紧邻窗 `[i, i+3)` 与 `[i+3, i+6)` 的窗口对齐效应。
   - `Break5Down+0 → !CoresOverlap+0`（支持 2,401）：**方向正确但接近定义推论，且受等价类代表选择放大**。一方面，`Break5Down+0` 要求回试段 `s_5` 整体严格低于前核下沿 `ZD_a`，所以任何包含 `s_5` 的三段枢 `b = (s_3, s_4, s_5)` 其核上沿 `ZG_b ≤ s_5.hi < ZD_a`，核必然不重叠（实测 2,401 例中 1,489 例 `[i+3, i+6)` 不成核，912 例为 `expansionDown`，0 例核重叠）。另一方面，在 `classes.json` 中 `CoresOverlap+0` 与 `ExtRunGe6+0` 同属一个等价类且 `CoresOverlap+0` 优先级更高（2 对 16），因此「五段枢在第 6 段 `s_5` 脱核破坏则延伸长不能达到 6（`!ExtRunGe6+0`）」这一近乎定义的事实被出题器改写为 `Break5Down+0 → !CoresOverlap+0` 呈现。
   - `!Up+0 → !Break4Down+0`（逆否：`Break4Down+0 → Up+0`，支持 4,358）：**基本无缠论实质内容，属奇偶交替记账**。四段中枢在严格交替折线上 `s_0, s_2, s_4` 同向，`Break4Down+0` 要求回试段 `s_4` 向上，直接迫使 `s_0` 向上（对应 `Break5Up+0` 亦有同款奇偶规律 `!Up+0 → !Break5Up+0`）。这只反映固定段数加交替奇偶性，不涉及中枢几何或买卖点动力学。
