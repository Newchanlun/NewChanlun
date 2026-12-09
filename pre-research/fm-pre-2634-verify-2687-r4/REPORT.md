# PR #2687 第四轮非作者独立验收报告

- 结论：独立验收：PASS+NOTES
- PR 评论：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7535930664
- verifier：gemini-4-neon / high，Mac 独立进程，非返修作者，与返修作者不同家族
- head_sha：`16f0484dfd6db71c6d94e60cda389d0229933e19`
- parent_sha：`0b5a755f33da38b85ae888734be6339644de8836`
- base_sha：`e5cc437a8884bdab33d85c76bb1093618b98c27f`
- base_branch：`main`（远端 `origin/main` 核验时为 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`）
- patch_id：`7f5331e2882d738e2c87bfe0e345c667d0140a70`

## 一、环境与初始磁盘余量

共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程只读未做任何写操作、未执行 `git fetch` 或新建工作树。工作目录建于 OrbStack Ubuntu 原生文件系统 `/var/tmp/fm-pre-2634-verify-2687-r4/`（无 blob 稀疏克隆 `formal_math`、`formal_lab`、`scripts`），从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制唯一独占依赖副本至 `/var/tmp/fm-pre-2634-verify-2687-r4/packages` 并逐项核验 `realpath` 无回指金源后恢复属主写权限。构建与测试全程 `LEAN_NUM_THREADS=4` 串行执行，未触发 Mathlib 重编。

### 宿主机 `df -h`（开工前）

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    57Gi    22%    459k  599M    0%   /
/dev/disk3s5         926Gi   824Gi    57Gi    94%     16M  599M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   909Gi    22Gi    98%     13M  227M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    58Gi    54Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux `df -h`（开工前 / 复制依赖后）

开工前：`/dev/vdb1` 总量 112G，已用 58G，可用 55G（52%）。
复制独占依赖副本后：`/dev/vdb1` 总量 113G，已用 65G，可用 48G（58%）。

## 二、本轮范围

前三轮对未改动部分的通过结论沿用：
- 第一轮：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7533768138
- 第二轮：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7534571348
- 第三轮：https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7535227211

本轮审查第三个返修提交 `16f0484dfd6db71c6d94e60cda389d0229933e19`，并全面攻击主控对 `memo` 等价性给出的三条前提与全部规定方向。

## 三、四项阻断清单核验结果

### 1. 返修越界：通过

- 命令：`git --no-pager diff --name-status 0b5a755f33da38b85ae888734be6339644de8836 16f0484dfd6db71c6d94e60cda389d0229933e19`（退出 0）
- 触及路径仅三处：`formal_lab/README.md`、`formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py`。
- 命令：`git diff e5cc437a8884bdab33d85c76bb1093618b98c27f 16f0484dfd6db71c6d94e60cda389d0229933e19 | git patch-id --stable`（退出 0）
- 输出：`7f5331e2882d738e2c87bfe0e345c667d0140a70`，与任务书一致。

### 2. 等价仍可破：通过

- 脚本：`attack_memo.py`（经 `run_attack.sh` 运行，退出 0，日志见 `attack_memo.log`）。
- 前提 1（`MEMO_REST` 白名单与无绑定）：
  - 依赖箭头 `(i : Fin 2) → ...`、`letI i := i + 1`、`letI xs := xs.drop 1`、`fun i => ...` 均被 `load_local` 拒绝并报「只允许比较、字面量与逻辑连接」。
  - 括号失衡、`some` 无空格紧贴塔首元、阿拉伯数字 `٥` 作窗口宽度、`walkRow` 缺 `[] 0`、`confirmedRow` 多 `[] 0`、NBSP `\u00a0`、原始 `\x00` 均无法绕过 Lean 编译（编译期退出 1，无静默错值）。
- 前提 2（窗口 `w ≤ span[1]` 与外层守卫）：
  - 单塔首元 `w=5, span=[0,4]`、多塔首元 `w=4,6` 配 `span=[0,5]` 均被 `load_local` 以「超出 span 上界」拒绝；`w=15, span=[0,15]` 被「超出稠密编码的 4 位排名」拒绝。
  - 边界 `w=0, span=[0,1]` 与前导零 `take 05` 实测在 6 段 `mask` 模式与 4 到 7 段 `io` 模式下均与 `memo: false` 逐字节一致。
- 前提 3（缓存键、稠密窗口、嵌入构造与 `walkRow_mapEmb` 论证）：
  - 核对 `formal_math/Chan/Proofs/CanonicalTowerExistence.lean:542`（`CanonicalTower.prices`）：第 `k` 段 `source` 为 `⟨k, k+1, _⟩`，方向为 `if a < b then .up else .down`，区间为 `⟨min a b, max a b, _⟩`，端价为 `a`、`b`，与总长度 `n` 无关。
  - 核对 `formal_math/Chan/Defs/Alt/Basic.lean:71`（`Seg.mapEmb`）与 `formal_math/Chan/Defs/Path/Symmetry.lean:22-32`（`OrderEmb`、`mapBarEmb`）：`Seg.mapEmb` 保持 `dir` 与 `source`，对 `range`、`entry`、`exit` 施加严格保序映射 `f.apply`。
  - 核对 `formal_lab/ChanLabTools/SmallModel.lean:214-238`（`denseSliceCode`、`memoTower`）：`load_local` 约束 `w ≤ 14`，故 `w+1 ≤ 15` 个价位对应的稠密秩落于 `0..14 < 16`，同缓存 `w` 固定，4 位累加编码严格单射；实测 `w=14` 满 15 秩序列与高位大价位 `[100,110,...,240]` 编码相同（`5124095576030430`）且与反序、尾交换序列严格不等。
  - 核对 `formal_lab/ChanLab/Proved/Tower/RowInvariance.lean:79-179` 与 `formal_math/Chan/Defs/Level/Rule.lean:111-144`：`walkRow_mapEmb`、`confirmedRow_mapEmb` 及三条现行规则的 6 条具体推论无任何关于 `xs` 的结构前提（对任意 `List (Seg A)` 与任意 `OrderEmb A B` 成立）。
  - 由此，给定同位置 `i` 与同 `denseSliceCode` 且 `i + w ≤ n`，两段窗口均为同一稠密窗口（价位取秩 `0..m`，第 `t` 段 `source = ⟨i+t, i+t+1⟩`）经严格单调嵌入 `j ↦ p_j`（`j > m` 时 `p_m + (j - m)`）之像，故塔首元必然相等。第 3 条论证严格成立。
- 各规定方向实测（17 列综合表，含多塔首元/多规则/多函数、不同列共享同一塔首元文本但 `span` 不同且混入 `memo: false, span=[0,4]` 列、`span[0] > 0`、`¬` 与 `!` 及 `=`/`≠` 比较两侧、前导零与 `w=0`）：
  - `len 6..6`（确认 `memo` 走 `mask` 模式，`plain` 走 `cells` 模式）：`objects.tsv` 逐字节相等（124102 字节）。
  - `len 4..7`（确认 `memo` 走 `io` 模式，`small` 分片同一进程跨 `n=4,5,6` 共用缓存，7 段 4 分片）：与全部 `memo: false` 逐字节相等（1264374 字节）。
  - 同一进程内直接依次跑 `writeLocalMaskRowsIO 6` 与 `writeLocalMaskRowsIO 7` 共用同一 `makeLocalMaskIO` 实例：与无缓存逐字节相等。
  - 分片独立性：`len 7..7` 4 分片并发与单进程 `writeLocalMaskRowsIO 7` 逐字节相等（1123112 字节）。
  - 7 段对象直接表达式求值抽检（`[0,3,1,4,2,5,3,6]` 位置 0 与 1）：结果 `true`/`true` 与对象表位图一致。

### 3. 误伤或回归：通过

- 构建：`build_head.sh`（退出 0，1934 jobs，见 `build_head.log`）。
- 载入 `tower.json`：`run_head_checks.sh` 确认 24 项全部载入成功（`TOWER_COUNT 24`）。
- `python3 -I formal_lab/tools/lab.py admit --check`：退出 0，输出 `LAB GREEN OK 283`（见 `admit_check.log`）。
- `python3 -I formal_lab/tools/sm.py selftest`：退出 0，末行 `{"selftest":"通过"}`（见 `selftest.log`）。
- 7 段回归对照：`run_compare_worktrees.sh`（退出 0，见 `compare_worktrees.log`）在独立工作树 `31054bfa06205363ff2f7d9f4ce2d596ac1639a3` 运行同命令，`objects.tsv` 与 `head_sha` 经 `cmp` 逐字节一致（1270294 字节，SHA-256 均为 `84d83e64bd7ca3369c6d8261eff43fb389f4fe8ae918b69a285572b19283d2f9`）。

### 4. 默认行为变了：通过

- `run_compare_worktrees.sh`（退出 0，见 `compare_worktrees.log`）在独立工作树 `e5cc437a8884bdab33d85c76bb1093618b98c27f` 运行默认 `sm.py mine --len 3..6`，与 `head_sha` 对比：
  - `objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 五个文件经 `cmp` 全部逐字节相同。
  - `basis.jsonl` 去掉 `probe_ms` 后 43 行逐行一致。

## 四、观察（非阻断）

1. `formal_lab/tools/sm.py:997` 在 `n ≥ 7` 分片执行时以只写模式 `"wb"` 打开 `shard_path`，而 `Lean.run`（`sm.py:120-122`）在进程非零退出时对 `output` 调用 `seek`/`read` 读取尾部诊断，会抛出 `io.UnsupportedOperation: read`，掩盖原始 Lean 编译报错（单进程路径 `sm.py:961` 使用 `"w+b"`）。建议后续改为 `"w+b"`。
2. `formal_lab/tools/sm_mine.py:10-22` 的 `TOWER_HEAD` 与 `MEMO_REST` 未加 `re.ASCII` 标志，且 `(?:\s+\[\]\s+0)?` 对 `walkRow`/`confirmedRow` 共用，导致阿拉伯数字、NBSP、缺/多 `[] 0`、括号失衡或原始 `\x00` 延迟到 Lean 编译期报错；均不导致静默错值。
3. 同表混用 `memo: true` 与 `memo: false` 列时，在 `mask`/`io` 模式下非 `memo` 列与共享变量位于同一函数体，局部名 `n`、`acc`、`key`、`smShared*` 处于作用域中；虽不影响 `memo: true` 列，若非 `memo` 列引用同名全局标识符存在被遮蔽风险。
4. `origin/main` 已推进至 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`，PR 当前 `base_sha` 与 merge-base 仍为 `e5cc437a8884bdab33d85c76bb1093618b98c27f`。

## 五、归档文件索引

- `REPORT.md`：本验收报告
- `pr_comment.md`：发送至 PR #2687 的评论原文
- `setup_deps.sh`、`build_head.sh`、`run_attack.sh`、`attack_memo.py`、`run_head_checks.sh`、`run_compare_worktrees.sh`：验证脚本
- `build_head.log`、`attack_memo.log`、`head_checks.log`、`admit_check.log`、`selftest.log`、`mine_head_7.log`、`mine_head_36.log`、`mine_31054_7.log`、`mine_base_36.log`、`compare_worktrees.log`：运行日志
