独立验收：PASS+NOTES

- verifier：gemini-4-neon / high，Mac 独立进程，非返修作者，与返修作者不同家族
- head_sha：16f0484dfd6db71c6d94e60cda389d0229933e19
- base_sha：e5cc437a8884bdab33d85c76bb1093618b98c27f
- base_branch：main
- patch_id：7f5331e2882d738e2c87bfe0e345c667d0140a70

本轮范围：前三轮对未改动部分的通过结论沿用（第一轮 https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7533768138 ，第二轮 https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7534571348 ，第三轮 https://github.com/Newchanlun/NewChanlun/pull/2687#issuecomment-7535227211 ），本轮审第三个返修提交 `16f0484dfd6db71c6d94e60cda389d0229933e19` 与 `memo` 等价论证的三条前提。

## 四项结果

1. 返修越界：通过。`git --no-pager diff --name-status 0b5a755f33da38b85ae888734be6339644de8836 16f0484dfd6db71c6d94e60cda389d0229933e19`（退出 0）仅修改 `formal_lab/README.md`、`formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py` 三个文件，未越界；`git diff e5cc437a8884bdab33d85c76bb1093618b98c27f 16f0484dfd6db71c6d94e60cda389d0229933e19 | git patch-id --stable`（退出 0）核对为 `7f5331e2882d738e2c87bfe0e345c667d0140a70`。
2. 等价仍可破：通过。执行对抗测试脚本 `run_attack.sh`（调用 `attack_memo.py`，退出 0）并逐条核对源码与 Lean 定理：
   - 前提 1（白名单与无绑定）：`(i : Fin 2) → ...`、`letI i := i + 1`、`letI xs := xs.drop 1`、`(fun i => ...)` 均被 `load_local` 拒绝；括号失衡、`some` 无空格紧贴塔首元、阿拉伯数字 `٥` 作窗口宽度、`walkRow` 缺 `[] 0`、`confirmedRow` 多 `[] 0`、NBSP `\u00a0` 与原始 `\x00` 虽通过 `load_local`，但在 Lean 编译阶段一律报错退出 1，无法产出静默错值。
   - 前提 2（窗口 `w ≤ span[1]` 与外层守卫）：单首元 `w=5, span=[0,4]`、多首元 `w=4,6` 配 `span=[0,5]` 均被 `load_local` 以「超出 span 上界」拒绝；`w=15, span=[0,15]` 被「超出稠密编码的 4 位排名」拒绝；边界 `w=0, span=[0,1]` 与前导零 `take 05` 通过载入且在 6 段（`mask` 模式）与 4 到 7 段（`io` 模式）上与 `memo: false` 逐字节一致。
   - 前提 3（缓存键、稠密窗口、嵌入与 `walkRow_mapEmb` 论证）：论证成立。核对 `CanonicalTower.prices`（第 `k` 段 `source` 固定为 `⟨k, k+1⟩`，方向与 `Bar` 仅依赖 `key[k]`、`key[k+1]` 的序关系）、`Seg.mapEmb`（保持 `dir` 与 `source`，对 `range`/`entry`/`exit` 施加 `f.apply`）、`denseSliceCode`（`w ≤ 14` 时每项秩落入 `0..14 < 16`，同缓存 `w` 固定故 4 位编码单射；实测 `w=14` 满 15 秩与高位价位 `100..240` 一致且单射）及 `ChanLab.Proved.Tower.RowInvariance` 中 6 条无前提 `*_mapEmb` 定理（量化任意 `List (Seg A)` 与 `OrderEmb`，由主线 `InterfaceLaws` 导出），确认对给定位置 `i` 与窗口 `w`（且 `i + w ≤ n`），同键两窗口均为同一稠密窗口经严格保序嵌入 `j ↦ p_j`（`j > m` 时 `p_m + (j - m)`）所得之像，故塔首元必相等。
   - 各方向实测（17 列综合表，覆盖同一命题多塔首元与多规则/多函数、不同列共享同一塔首元文本但 `span` 不同且混入 `memo: false` 的更短 `span=[0,4]` 列、`span[0] > 0` 如 `[1,6]`/`[2,7]`、塔首元出现在 `¬` 与 `!` 下及 `=`/`≠` 比较两侧）：6 段 `mask` 对 `cells` 逐字节相同（124102 字节），4 到 7 段 `io`（含 `small` 分片同一进程跨 `n=4,5,6` 共用缓存与 7 段 4 分片）对 `cells` 逐字节相同（1264374 字节）；同一进程内直接依次运行 `n=6` 与 `n=7` 共用同一 `makeLocalMaskIO` 实例与无缓存逐字节相同；7 段 4 分片并发与单进程 `writeLocalMaskRowsIO 7` 逐字节相同（1123112 字节）；7 段对象直接表达式求值与对象表位图一致。
3. 误伤或回归：通过。`run_head_checks.sh` 与 `run_compare_worktrees.sh`（均退出 0）：`tower.json` 24 项全部载入成功（`TOWER_COUNT 24`）；`head_sha` 与 `31054bfa06205363ff2f7d9f4ce2d596ac1639a3` 运行 `sm.py mine --len 7..7 --local formal_lab/tools/smallmodel/tower.json --import ChanLab.Proved.Tower.RowInvariance` 产出的 `objects.tsv` 经 `cmp` 逐字节一致（1270294 字节，SHA-256 均为 `84d83e64bd7ca3369c6d8261eff43fb389f4fe8ae918b69a285572b19283d2f9`）；`python3 -I formal_lab/tools/sm.py selftest` 退出 0 末行 `{"selftest":"通过"}`；`python3 -I formal_lab/tools/lab.py admit --check` 退出 0 输出 `LAB GREEN OK 283`。
4. 默认行为变了：通过。`run_compare_worktrees.sh`（退出 0）在独立工作树对比 `head_sha` 与 `base_sha` 运行 `sm.py mine --len 3..6`：`objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 五个文件经 `cmp` 全部逐字节相同，`basis.jsonl` 去掉 `probe_ms` 后 43 行逐行一致。

## 观察

- `formal_lab/tools/sm.py:997` 在 `n ≥ 7` 分片执行时以只写模式 `"wb"` 打开 `shard_path`，而 `Lean.run`（`sm.py:120-122`）在进程非零退出时对 `output` 调用 `seek`/`read` 读取尾部诊断，会触发 `io.UnsupportedOperation: read`，覆盖真实的 Lean 编译报错（单进程分支 `sm.py:961` 使用的是 `"w+b"`）。不影响正常运行的等价性与结果，建议后续顺手改为 `"w+b"`。
- `formal_lab/tools/sm_mine.py:10-22` 的 `TOWER_HEAD` 与 `MEMO_REST` 未指定 `re.ASCII`，且 `(?:\s+\[\]\s+0)?` 对 `walkRow`/`confirmedRow` 共用，导致阿拉伯数字、NBSP、缺/多 `[] 0`、括号失衡或原始 `\x00` 会延迟到 Lean 编译期报错而非载入期拦截；均不会导致静默错值。
- 同表混用 `memo: true` 与 `memo: false` 列时，在 `mask`/`io` 模式下非 `memo` 列与共享变量同处 `localMask`/`makeLocalMaskIO` 函数体内，局部名 `n`、`acc`、`key`、`smShared*` 处于词法作用域中（`memo: true` 列受白名单约束无法引用这些名字）；若自定义非 `memo` 属性恰引用同名全局标识符，存在被局部变量遮蔽的风险。
- 远端 `origin/main` 已推进至 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`，本 PR 的 `base_sha` 与 merge-base 仍为 `e5cc437a8884bdab33d85c76bb1093618b98c27f`（符合本轮未追平状态），合入前按仓库分支保护要求处理追平即可。
