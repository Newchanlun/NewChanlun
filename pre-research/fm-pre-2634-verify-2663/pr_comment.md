独立验收：PASS+NOTES
verifier：gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族
head_sha：6843702b8e7f793cd6d6a1c41b432a9691a4f89a
base_sha：b39a675e24bd9bbc53292fc1e1b5f6d895dc138f
base_branch：main
patch_id：b4f286787143d69e5dadcf400dbe76ce02c3ede1

1. 越界：未命中。`git --no-pager diff --name-status` 仅含 `M formal_lab/tools/smallmodel/local.json`（退出码 0），`check_scope.py`（退出码 0）确认原 78 项 JSON 与前 78 行逐字节不变，第 79 行仅追加逗号并在末尾追加 8 项。
2. 不是主线定义：未命中。`lake env lean check_defs_and_backing.lean`（退出码 0）精化并枚举 8 项全部常量，`Chan.*` 引用仅含 `Center.window?`、`Center.departureIndex?`、`Level.extRun`、`Alt.Dir.{up|down}`、`Alt.Seg` 与 `Center`，无任何直接价位或区间端点比较。
3. 读出了 span：未命中。`lake env lean --run check_span_runner.lean`（退出码 0）对 `zigzag` 空间 5 至 8 段全部 250,564 条序型（562 / 3,618 / 26,586 / 219,798）及每个合法位置执行截断、两组不同合法共端延续替换及前缀丢弃共 20,198,556 次核对，三类差异均为 0；并由 `check_span_proof.lean`（退出码 0）对一般段列证毕后缀无关性。
4. 说明与求值不符：未命中。`check_semantics.py`（退出码 0）经 `sm.py table --vocab` 对 `zigzag` 4 至 7 段全部 30,868 条序型做 Lean 求值并与两份独立纯 Python 实现逐对象比对（差异 0，且与 `mine` 的 `objects.tsv` 全部 578,712 个格位一致）：`Break3*` 在 118,424 个对象上恒假；`Break4*` 各 4,358/87,556、`Break5*` 各 2,401/56,790、`BreakW7*` 各 3,522/26,586 均为非零支持；289,356 次镜像对偶检查差异为 0。
5. 背书不实：未命中。`check_defs_and_backing.lean`（退出码 0）确认主线 `formal_math/Chan/Proofs/InterfaceLaws.lean:676` 存在 `departureIndex?_mapEmb` 且陈述 `departureIndex?` 在严格保序嵌入 `OrderEmb` 下的不变性，其余用到的 `window?`、`extRun`、`List.take` 均已有对应保序定理并可直接证出 8 项不变性。
6. 弄坏出题与自测：未命中。`python3 -I formal_lab/tools/sm.py selftest` 退出 0 且末行为 `{"selftest":"通过"}`；`python3 -I formal_lab/tools/lab.py admit --check` 退出 0 且输出 `LAB GREEN OK 142`；`python3 -I formal_lab/tools/sm.py mine --len 3..7 --out <dir>` 退出 0（候选 3,729、等价类 31、规范形 388、基 91），且 `cd formal_lab && lake env lean <dir>/Candidates.lean` 退出 0。

### 观察

1. **`Break3*` 恒假与 PR 正文论证细节**：`Break3Up+0` 与 `Break3Down+0` 恒假结论成立；在 4 至 7 段全部中枢窗口不截断实测 `thirdShapeAt z d segs z.stop` 亦恒为 0 命中。PR 正文「跳空离开段从中枢末段端点出发到不了核的另一侧」表述略粗：在 4 至 7 段 `zigzag` 上 `segs[z.stop]` 整段处于核外单侧（`leavesUp` / `leavesDown`）实际出现 23,632 次；真正封死 `k = z.stop` 的是方向交替与共端重叠的联合约束（以向上为例，`back.dir = .down` 迫使 `leave.dir = .up` 与末覆盖段 `prev.dir = .down`，于是 `leave.range.lo = prev.exit = prev.range.lo ≤ core.hi`，与 `leavesUp leave` 矛盾），且 `Break3*` 因 `xs.take (i+4)` 截断令 `k = i+3` 的回试段 `i+4` 本就不存在。
2. **恒假文字并入等价类（已知问题，不阻断）**：`mine --len 3..7` 中 `!Break3Up+0` 与 `!Break3Down+0` 进入 `always.json`，并在 `classes.json` 中与其他 10 个恒真文字组成 12 成员等价类（PR 正文记 13 个，实测为 12 个），修复归 PR #2665。
3. **`BreakW7*` 在 3 至 7 段暂不进基**：`BreakW7Up+0` / `BreakW7Down+0` 的 `span` 为 `[0, 7]`，在 `--len 3..7` 内只在长度 7 有 3,522 个正例，因未跨两个长度暂未进入 `basis.jsonl`，需 `--len 3..8` 以上才参与出题基；在长度 7 位置 0 上实测为 `Break4`、`Break5` 与六段破坏（1,515 例）的互斥并。
4. **三条 3 至 7 段无反例规律的缠论语义评估**：
   - `!ExpansionDown+0 → !Break4Down+0`（逆否 `Break4Down+0 → ExpansionDown+0`，支持 2,338）：有真实结构内容，但含窗口对齐假象。四段枢在 `s_3, s_4` 三卖后，下一向下段 `s_5` 必与 `s_3, s_4` 成新三段枢 `b` 且核严格低于前枢 `a`；又因紧邻窗 `[i+3, i+6)` 把连接离开段 `s_3` 纳入 `b.zSegs`，`b.zZone` 上沿达 `s_3.hi ≥ ZD_a ≥ a.zZone.hull.lo`，使 2,338 例全部落入 `expansionDown` 而不可能分离。数学上非平凡，但在缠论走势分解中后枢不应吞入连接段 `s_3`，因此「必扩展而不分离」部分源于固定紧邻三段切片。
   - `Break5Down+0 → !CoresOverlap+0`（支持 2,401）：方向符合教义但接近定义推论，且受等价类代表选取放大。回试段 `s_5` 整体低于 `ZD_a`，故任何含 `s_5` 的三段枢核上沿 `ZG_b ≤ s_5.hi < ZD_a`，绝不与前核重叠（2,401 例中 1,489 例 `[i+3, i+6)` 不成核，912 例为 `expansionDown`）。同时因 `classes.json` 将 `CoresOverlap+0` 与 `ExtRunGe6+0` 合并并以高优先级的 `CoresOverlap+0` 作代表，「第 6 段脱核破坏则同核延伸不满 6 段（`!ExtRunGe6+0`）」这一近乎定义的事实被改写为此形式。
   - `!Up+0 → !Break4Down+0`（逆否 `Break4Down+0 → Up+0`，支持 4,358）：几乎无缠论实质内容，属交替折线的奇偶记账。四段枢下 `s_0` 与回试段 `s_4` 相隔四步必然同向，向下破坏要求 `s_4` 向上，直接固定首段 `s_0` 向上（五段向上破坏同理有 `!Up+0 → !Break5Up+0`）。

验收脚本、报告与日志归档于 `fm-pre-2634-verify-2663`（将同步至 `wip/fm-pre-research-mirror`）。
