# PR #2681 非作者独立验收报告

## 验收结论

独立验收：PASS+NOTES

- verifier：gemini-4-neon / high，Mac 独立进程，非作者，与作者不同家族
- repo：`Newchanlun/NewChanlun`（PR #2681）
- base_branch：`main`
- base_sha：`452c9276cf6bd2e8c57f393d39af854d80b6da55`
- head_sha：`da90b7972d1fbc3afe57d3c6d83231a4bf641dc4`
- patch_id：`cd787665963141ff72e873905e18cd5e8430961d`（经 `git diff 452c9276cf6bd2e8c57f393d39af854d80b6da55 da90b7972d1fbc3afe57d3c6d83231a4bf641dc4 | git patch-id --stable` 实算，与作者侧一致）
- 远端头变动说明：开工读取 PR #2681 时远端头为 `da90b7972d1fbc3afe57d3c6d83231a4bf641dc4`（`baseRefOid = 452c9276cf6bd2e8c57f393d39af854d80b6da55`）；验收收尾前复查 PR #2681 元数据时，远端头已推进至 `fdb3cdfc7a699a10103bf3c71ea8fee320b126ca`（`baseRefOid = 931fe91b72cac43d9a13d4e26d650a731cd3fc2f`）。本验收严格只针对冻结对 `452c9276cf6bd2e8c57f393d39af854d80b6da55..da90b7972d1fbc3afe57d3c6d83231a4bf641dc4`，结论仅绑定该冻结对与 `patch_id`。

## 环境与磁盘快照

- 主机环境：macOS（Apple Silicon）+ OrbStack Linux（`ubuntu questing arm64`），`LEAN_NUM_THREADS=4`
- 工具链：经 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- 独占依赖副本：由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.3G）通过 `cp -a` 复制到 Orb 原生文件系统 `/var/tmp/fm-pre-2634-verify-2681/repo/formal_math/.lake/packages`，全程未修改金源权限，未触发 Mathlib 重编。
- `df -h` 摘要（完整快照见 `logs/00_df.log`）：
  - macOS `/` 与 `/System/Volumes/Data`：926Gi，开工余量 58Gi（复制独占副本后 50Gi）
  - `/Volumes/AgentStorage`：931Gi，可用 24Gi（98%）
  - OrbStack `/` (`/dev/vdb1`)：113G，开工可用 55G（复制独占副本后可用 48G）

## 六项阻断清单逐项核验

1. **越界（PASS，附注记）**：`git --no-pager diff --name-status 452c9276..da90b797`（退出码 0）仅含四个规定路径：`A formal_lab/ChanLab/Proved/Tower/Prefix.lean`、`A formal_lab/ChanLab/Proved/Tower/PrefixCases.lean`、`A formal_lab/ChanLabTools/TowerPrefix.lean`、`M formal_lab/ledger.jsonl`。台账由 176 行增至 218 行，`git diff` 为 `42 +`、`0 -`，原有 176 行逐字节无删改且相对顺序不变。注记：因 `formal_lab/tools/lab.py:45,451` 强制台账按 `name` 字典序规范化输出（否则 `admit --check` 报 `LEDGER_CANONICAL` 失败），新增 42 条 `ChanLab.Tower.*` 位于排序后的对应位置（第 136 至 211 行之间）而非物理文件末尾。
2. **构建、入库、自测（PASS）**：
   - `cd formal_lab && MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools`：退出码 0，`Build completed successfully (1926 jobs).`（日志 `logs/01_lake_build.log`）。
   - `python3 -I formal_lab/tools/lab.py admit --check`：退出码 0，输出 `LAB GREEN OK 218`（日志 `logs/02_lab_checks.log`）。
   - `python3 -I formal_lab/tools/lab.py selftest`：退出码 0，末行 `LAB SELFTEST GREEN 45/45`（日志 `logs/02_lab_checks.log`）。
3. **公理与禁用写法（PASS）**：
   - 对三个新文件执行禁用词正则扫描（`sorry|native_decide|partial|unsafe|implemented_by|extern|axiom`），零命中（grep 退出码 1）。
   - 经 `check_axioms_and_stmts.lean` 对台账新增全部 42 条声明逐一运行 `#print axioms` 并由 Python 脚本断言（退出码 0，日志 `logs/03_axioms_and_stmts.log`），42 条全部只依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集，无 `sorryAx`、`Lean.ofReduceBool` 或自定义公理。
4. **前提真伪与可满足性（PASS）**：
   - 差分未触及 `formal_math/` 与 `formal_lab/ChanLab/Proved/Tower/Evaluator.lean`。
   - 经 `set_option pp.all true in #check` 核实（日志 `logs/03_axioms_and_stmts.log`），一般定理引用均为全限定主线或已合入原物：`Chan.Defs.Level.InterfaceLaws`、`Chan.Defs.Level.DeterministicRule`、`Chan.Defs.Level.BlockRule.confirmed`、`Chan.Defs.Level.Stage.ascend`、`ChanLab.Tower.walkRow`、`Chan.Proofs.CanonicalTower.winners`、`ChanLab.Tower.canonicalCuts`。
   - 三条规则实例定理（`PrefixCases.lean:37-122`）除前缀关系、自由参数（层深、层号、方向策略、序列）及行存在假设外不带额外前提；核心前提组合在 `PrefixCases.lean` 中由三条主线规则直接实例化（`carryNine_interfaceLaws`/`carry_det`、`nocap_interfaceLaws`/`nocap_det`/`nocap_total`、`sameLevel_interfaceLaws`/`sameLevel_zero_det`/`same0_total`），非空洞成立。
5. **陈述与正文一致性（PASS）**：
   - 逐条核对 10 条核心定理（`Prefix.lean:177,184,458,601` 与 `PrefixCases.lean:37,67,108,115,126,135`）及内核 `#check` 输出，全部推出 PR 正文 Summary 主张：
     - `confirmedCuts_stable` 对任意层号 `m : Nat` 全称量化，两个存在与前缀结论均落在延长后的 `base'` 上；
     - `confirmedRow_mono` 左侧为短序列 `xs`，右侧为长序列 `ys`；
     - 两条反面见证 `carry_unconfirmed_cut_rewritten` 与 `carry_unconfirmed_tower_rewritten` 经独立 `#eval` 核验（日志 `logs/03_axioms_and_stmts.log`）：`short.len=6`，`long.len=7`，`isPrefix=true`；短序列 `walkRow=[4]`、`confirmedRow=[]`、`canonicalCuts=[[0, 4]]`、`confirmedCuts=[]`；长序列 `walkRow=[7]`、`confirmedRow=[7]`、`canonicalCuts=[[0, 7]]`、`confirmedCuts=[[0, 7]]`，与正文逐字一致。
6. **定义名实相符与非空洞（PASS）**：
   - 独立编写 Lean 参照实现 `refConfirmedRow`（`ref_check.lean`），直接调用主线 `Chan.Proofs.CanonicalTower.winners` 与 `r.confirmed`，逐步推进，遇不唯一或未确认即停，未调用 `confirmedWalk` 或 `confirmedRow`。
   - 借用已合入的 `ChanLabTools.SmallModel.visitZigzag` 在 4 到 7 段全部 30,868 个稠密序型上对三条规则第 0 层与 `ChanLab.Tower.confirmedRow r 0 xs` 逐对象比较（共 92,604 次比对），结果见下表（日志 `logs/04_ref_check_4_to_6.log`、`logs/05_ref_check_7.log`）：

| 段数 | 稠密序型数 | 规则 | 不一致数 | `confirmedRow` 非空序型数 | `walkRow` 切点总数 | `confirmedRow` 切点总数 | 去末段改写序型数 | 去末段改写且短已确认非空 |
|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 4 | 102 | carry | 0 | 0 | 6 | 0 | 0 | 0 |
| 4 | 102 | nocap | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 102 | same0 | 0 | 96 | 96 | 96 | 0 | 0 |
| 5 | 562 | carry | 0 | 0 | 96 | 0 | 0 | 0 |
| 5 | 562 | nocap | 0 | 76 | 76 | 76 | 0 | 0 |
| 5 | 562 | same0 | 0 | 516 | 516 | 516 | 0 | 0 |
| 6 | 3,618 | carry | 0 | 0 | 876 | 0 | 0 | 0 |
| 6 | 3,618 | nocap | 0 | 708 | 708 | 708 | 0 | 0 |
| 6 | 3,618 | same0 | 0 | 3,316 | 6,408 | 6,408 | 0 | 0 |
| 7 | 26,586 | carry | 0 | 2,388 | 9,212 | 2,388 | 2,388 | 0 |
| 7 | 26,586 | nocap | 0 | 7,586 | 7,586 | 7,586 | 0 | 0 |
| 7 | 26,586 | same0 | 0 | 24,160 | 47,520 | 47,520 | 0 | 0 |

   - 全部 12 格不一致数为 0；九段规则在 4 到 7 段上 `confirmedRow` 非空序型数为 2,388（非 0，定义非空洞）。

## 观察

1. **7 段九段规则 2,388 与 2,388 的一一对应性**：重算 7 段九段规则得 `walkRow` 切点总数 9,212、已确认切点总数 2,388（占比 25.92%）、单序型最大已确认切点数 `maxConfLen = 1`、去末段切点被改写序型数 2,388（占比 8.98%），与正文完全一致。进一步交叉计数显示：`both = 2388`、`confOnly = 0`、`rwOnly = 0`，二者在 7 段上不仅同数，而且是严格的一一对应（集合完全重合，对称差为 0）。结构原因在于 7 段达不到九段封顶（`seed + 9 >= 9`），唯一产生已确认切点的路径是途径二（`earlyTimingPullback`）的两个分离 3 段中枢加离开段，其最小成块长度恰为 `3 + 1 + 3 = 7`；因此恰好在第 7 段刚凑齐后枢并触发升级时，一方面以评分 2 覆盖了前 6 段已有的普通脱核切点（评分 0，从而发生改写），另一方面成为已确认切点 `[7]`；反过来，第 7 段唯一能改写前 6 段普通脱核块的机制也只能是途径二升级。该重合是长度 7 落在途径二最小成块边界上的特例，到 8 段（正文已确认占比 42.25%、改写率 8.06%）即不再一一对应。
2. **改写全部发生在短序列已确认行为空的情形**：在 4 到 7 段上完全复现（全部 12 格 `rwShortConfNonEmpty = 0`）。对 7 段以内而言这也是必然结果：九段规则在 4 到 6 段上 `confirmedRow` 恒为空（0 个非空序型），因此 7 段去末段得到的全部 6 段短序列已确认行均为空；另两条规则 4 到 7 段改写数均为 0。
3. **按缠论语义评估九段规则的「已确认」判据**：
   - 作为「该块不会被延拓改写」的安全充分条件，现有判据（首个升级，或单段脱核档无更早升级的九段封顶块）是合理的，符合缠论第 20 课对中枢延伸、扩展与未定中阴状态的区分：未满九段且刚单段脱核时，后续若很快出现波动区间重叠的后枢（途径二扩展），确实会吞并前枢并改写切点。
   - 但从在线计算与缠论「中枢新生」语义看，该判据明显偏保守：它对未满九段的普通脱核块永远不确认，哪怕后续已经走出了波动区间与前枢彻底分离的新生中枢且该后枢自身已结束延伸（脱核或满 9 段），几何上已不可能再触发途径二扩展。经独立探针 `obs_trend_probe.lean`（日志 `logs/06_obs_trend_probe.log`）实测，17 段严格交替上升趋势 `[4,0,3,2,8,7,15,11,13,12,20,18,25,21,23,22,30,28]`（三座波动区间彻底分离的中枢）在 `carryNineRule` 下 `walkRow = [4, 14]`，但 `confirmedRow = []`，因为第一块 `j = 4` 永远未确认而阻断了整行确认。
   - 更自然的缠论已确认条件可增加「新生确立」分支：当普通脱核块 `z` 离开后的首个同级别中枢 `next` 已成核、与 `z` 波动区间彻底分离（`separatedUp` 或 `separatedDown`）、且 `next` 自身已停延（脱核或满 9 段）且此前无升级时，即确认前块 `z`。其代价是 `confirmed` 需向右多看至后枢停延，不如现行定义局部紧凑，且需在主线 `CarryNine.lean` 中同步重证 `InterfaceLaws`。
4. **台账行序与正文措辞差异**：PR 正文 Summary 与任务书均写「台账追加 42 行（新行追加在末尾）」，但 `formal_lab/tools/lab.py:45,451` 强制 `ledger.jsonl` 按 `name` 字典序规范化排列。实际提交中原有 176 行零删改，42 条新行按字典序插入在原第 136 至 211 行之间，这是通过 `admit --check` 的唯一合法形态。
5. **宇宙层级与 PR 头推进备注**：`noCapRule` 相关定理限定在 `P : Type`（宇宙 0），与主线 `nocap_interfaceLaws` 一致，而 `carry` 与 `same0` 为宇宙多态 `P : Type u`。另外，验收期间 PR #2681 远端头已推进至 `fdb3cdfc7a699a10103bf3c71ea8fee320b126ca`，如需合入新头应由流程按新 `head_sha` 与新 `patch_id` 复核。

## 评论回执

- PR #2681 验收评论：https://github.com/Newchanlun/NewChanlun/pull/2681#issuecomment-7529178396
