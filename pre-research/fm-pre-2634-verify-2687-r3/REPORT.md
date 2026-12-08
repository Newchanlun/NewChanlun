# PR #2687 第三轮非作者验收报告

- 结论：`独立验收：BLOCK`
- PR 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7535227211
- verifier：`gemini-4-neon / high，Mac 独立进程，非返修作者，与返修作者不同家族`
- 仓库：`Newchanlun/NewChanlun`
- `head_sha`：`0b5a755f33da38b85ae888734be6339644de8836`
- `base_sha`：`e5cc437a8884bdab33d85c76bb1093618b98c27f`
- `base_branch`：`main`
- `patch_id`：`39181418aff62a088cafa28a2a04b0ab6cb5fb8c`（自算与任务书一致）

## 1. 环境与磁盘预检（`df -h`）

### Mac 宿主 `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    50Gi    24%    459k  522M    0%   /
/dev/disk3s5         926Gi   832Gi    50Gi    95%     16M  522M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   909Gi    22Gi    98%     13M  235M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    59Gi    53Gi    53%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux (`ubuntu`) `df -h`

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   60G   54G  53% /
mac             927G  877G   50G  95% /mnt/mac
```

- 金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 实测大小 `7.3G`，经 `cp -a` 独占复制到 OrbStack 原生文件系统 `/var/tmp/fm-pre-2634-verify-2687-r3/packages`（仅此一份，只读使用，未修改金源，未触发 Mathlib 重编）。
- 工具链经 `scripts/fm_env.sh` 解析为 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，`LEAN_NUM_THREADS=4`，全程串行执行构建，未并行开多个 `lake build`。
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作、未执行 `git fetch` 或建工作树。

## 2. 本轮范围与 `patch-id` 核验

- 沿用范围：第一轮第 1、2、3、4、6、7 项（https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7533768138 ）与第二轮第 1、2、4、5、6 项（https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7534571348 ）。
- `gh pr view 2687 --repo Newchanlun/NewChanlun --json headRefOid,baseRefOid,baseRefName,state` 核对 `headRefOid = 0b5a755f33da38b85ae888734be6339644de8836`、`baseRefOid = e5cc437a8884bdab33d85c76bb1093618b98c27f`、`baseRefName = main`。
- `git diff e5cc437a8884bdab33d85c76bb1093618b98c27f 0b5a755f33da38b85ae888734be6339644de8836 | git patch-id --stable` 输出 `39181418aff62a088cafa28a2a04b0ab6cb5fb8c`，与任务书一致。

## 3. 五项阻断清单逐项核验

### 第 1 项：返修越界（通过）

- `git --no-pager diff --name-only 063091e838244ba39d8f37ad88269a1b0d284860 3c8a8857bf553b6e6dc16cba0fa95359f77543e0`（退出 0）：
  `formal_lab/README.md`、`formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py`。
- `git --no-pager diff --name-only 5c92e4ff4b39b0778f2afef6ddf7595388520719 e5cc437a8884bdab33d85c76bb1093618b98c27f`（退出 0）：
  `.github/workflows/ci.yml`。
- `git --no-pager diff 3c8a8857bf553b6e6dc16cba0fa95359f77543e0 0b5a755f33da38b85ae888734be6339644de8836 -- formal_lab formal_math`（退出 0）：空输出。

### 第 2 项：白名单仍可绕过（命中，BLOCK）

测试脚本：`probe_load_local.py`、`test_item2_bypasses.py`（`run_item2.sh`）、`test_item2_diag.py`、`test_item2_n6_and_eval.py`，均退出 0。

#### 各方向实测结果

1. 塔首元正则匹配被绑定变量或从更大表达式截出子串：
   - `fun`、`(i : Fin 2) →`、`letI i`、`letI xs`、`by` 均在 `load_local` 报错拒绝。
   - 紧贴前缀 `some(H) ≠ none` 能通过 `load_local`，但在 Lean 4 中 `memo: false` 自身报 `unexpected token '('`，`memo: true` 经 `prop.replace` 拼出 `somesmShared0` 报 `Unknown identifier`，未产出静默错值。
   - 后缀紧贴 `H0`、`H!` 及错参 `confirmedRow ... [] 0`、缺参 `walkRow` 均在 Lean 编译报错退出 1。
2. `\x00` 占位与源文本冲突：
   - 命题含真实 `\x00` 能通过 `load_local`（`MEMO_REST` 含 `\x00`），但 Lean 词法阶段无论 `memo` 真假均报 `expected token` 退出 1。
3. Unicode 或全角变体、注释、字符串字面量：
   - `--`、`/- -/` 与 `"..."` 均被 `load_local` 拒绝。
   - 正则未加 `re.ASCII`，全角数字 `５`/`３`、阿拉伯数字 `٥`、NBSP `\u00a0` 能通过 `load_local`，但在 Lean 均报 `expected token` 退出 1。
   - 塔首元内 `\n` 能通过 `load_local` 且编译运行，7 段对象表 `memo: true` 与 `memo: false` 逐字节一致（903932 字节）。
4. `!`、`¬` 与括号及相邻符号拼接：
   - `!(H.isSome) = false`、`!H.isSome = false`、`¬(H = none)`、`¬H = none`、`¬¬(H.isSome = true)`、`(H == some 3) = true`、`(H != none) = true`、`(H.isSome && !H.isNone) = true`、`H.isSome = true ∧ ¬(H = some 5)` 在 6 段（7236 对象）与 7 段（79758 对象）上 `memo: true` 与 `memo: false` 差异均为 0。
5. `some`、`none` 等名字遮蔽：
   - `MEMO_REST` 不含任何绑定语法，同命题内无法遮蔽 `some`、`none`、`true`、`false`、`xs`、`i`。`some H ≠ none`、`take 05`、`take 0` 在 7 段上与不标 `memo` 逐字节一致。
6. **命中阻断条件的绕过（`w > span[1]`）**：
   - 原因：`formal_lab/tools/sm_mine.py:55-62` 检查 `max(heads) > 14`，未检查 `max(heads) > span[1]`；`formal_lab/tools/sm.py:898, 919` 对标 `memo: true` 的共享项一律生成 `if i + w ≤ n then ... else none`，而在 `i + span[1] ≤ n < i + w` 时列仍求值，导致 `memo: true` 将塔首元错置为 `none`。
   - 7 段 CLI 复现（`WideMemo+0` 与 `WidePlain+0`，`carryNineRule`，`w = 6`，`span = [0, 4]`）：`sm.py mine --len 7..7 --local wide_w6_span4.json --import ChanLab.Proved.Tower.RowInvariance` 退出 0，`objects.tsv` 首行 `[true,true]`，差异 **7214 / 106344**；首例键 `[0,1,0,1,0,3,2,3]`、`i = 2`，直接 `#eval` 得 `head? = (some 3)`、`prop = true`，`WidePlain+0` 为 `true`，`WideMemo+0` 为 `false`。
   - 6 段 `let` 共享复现：差异 **894 / 10854**；首例键 `[0,1,0,1,0,3,2]`、`i = 1`，直接 `#eval` 得 `head? = (some 4)`、`prop = true`，`WidePlain+0` 为 `true`，`WideMemo+0` 为 `false`。
   - `.isNone = true` 反向版本（`WideW6Span4IsNone`）：6 段错 894/10854，7 段错 7214/106344（假错判为真）。
   - `noCapRule`、`w = 6`、`span = [0, 5]`（`WideW6Span5NoCap`）：6 段错 424/7236，7 段错 3540/79758。

### 第 3 项：白名单误伤（通过）

- `probe_load_local.py` 退出 0：`tower.json` 24 个属性全部载入无报错，`local.json` 86 个属性全部无 `memo` 标记。

### 第 4 项：取值与自测（通过）

- `build_head.sh`（`cd formal_lab && lake build --wfail ChanLab ChanLabTools`）：退出 0（1934 jobs）。
- `run_admit.sh`（`python3 -I formal_lab/tools/lab.py admit --check`）：退出 0，输出 `LAB GREEN OK 283`。
- `run_selftest.sh`（`python3 -I formal_lab/tools/sm.py selftest`）：退出 0，末行 `{"selftest":"通过"}`。
- `run_item4.sh`：`new_head` 与 `31054bfa06` 上运行 `sm.py mine --len 7..7 --local formal_lab/tools/smallmodel/tower.json --import ChanLab.Proved.Tower.RowInvariance`，`objects.tsv` 经 `cmp -s` 退出 0，SHA-256 均为 `84d83e64bd7ca3369c6d8261eff43fb389f4fe8ae918b69a285572b19283d2f9`（1270294 字节）。

### 第 5 项：默认行为变了（通过）

- `run_item5.sh` 退出 0：`new_head` 与 `new_base` 运行 `sm.py mine --len 3..6`，`objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 经 `cmp -s` 逐字节一致，`basis.jsonl` 去掉 `probe_ms` 后 43 行逐行一致。

## 4. 观察

1. 语法白名单本身已稳固，堵住 `max(heads) > span[1]` 只需在 `sm_mine.py:59` 补一条判断并补入 `selftest`；建议同时为 `TOWER_HEAD` 与 `MEMO_REST` 加 `re.ASCII` 并在替换前拒绝源文本含 `\x00`。
2. `formal_lab/tools/sm.py:997` 分片文件以 `"wb"` 打开，Lean 非零退出时 `Lean.run` 尝试 `output.read()` 抛出 `io.UnsupportedOperation: read`，建议改为 `"w+b"`。
