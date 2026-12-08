# FM-30（#2623）已落定项确认延迟：第一级证明报告

结论摘要：4 条冻结定理全部在第一轮证出，4 条内核见证全部通过，分支头全包 `lake build --wfail` 退出码为 0。

## 逐条结果表

| 定理名 | 结果 | 证明行数 | 第几轮 |
| :--- | :--- | ---: | ---: |
| `fm30SettledRangeAtEnd_causal_one` | 已证出 | 18（另含共享私有引理 `dropLast_snoc_cases` 33 行、`dropLast_append_tail_ge` 27 行） | 1 |
| `fm30SettledRangeAtEnd_not_causal_zero` | 已证出 | 23（另含私有引理 `exists_lt_of_nontrivial` 5 行） | 1 |
| `fm30Settled_getElem_append` | 已证出 | 6（复用 `dropLast_append_tail_ge`） | 1 |
| `fm30Settled_getElem_end_window` | 已证出 | 28（另含私有引理 `dropLast_mem_source_last_lt` 18 行，复用 `dropLast_append_tail_ge` 与 `fm30Settled_getElem_append`） | 1 |

统计：4 条冻结定理证出 4/4；4 条内核见证通过 4/4（`fm30Settled_end_delay_witness`、`fm30Settled_index_window_witness`、`fm30Settled_pending_rewrite_witness`、`fm30Settled_other_index_one_counterexample`）。无未证出项。

## 分支、提交与文件核对

- 分支名：`proof/fm-w4-fm30-settled`（基线自 `proof/fm-w4-fm30-delay` 头 `9b1485cd636c019c196054e8e16142b9d6965c49`）
- 头提交：`c6fd3fffc2c39f33c1ecba1bd6fa6e1d6df84c69`
- 本次 5 个提交（按时间先后）：
  1. `0550e7af9eaf8262858850823d93cabf73a111ee`：入库 `fm30SettledRangeAtEnd` 并证明 `fm30SettledRangeAtEnd_causal_one`
  2. `e9aebcaff426ab5ca37b1d7dc037ea5570c491a8`：证明 `fm30SettledRangeAtEnd_not_causal_zero`
  3. `dd20dc481de4eebc45d9f8e27d6210653db642c7`：证明 `fm30Settled_getElem_append`
  4. `fd5592c874a899c81e2e0cf430899cedbe10927b`：证明 `fm30Settled_getElem_end_window`
  5. `c6fd3fffc2c39f33c1ecba1bd6fa6e1d6df84c69`：入库 `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`
- 入库文件行数：
  - `formal_math/Chan/Proofs/KlineBasicsSettled.lean`：210 行
  - `formal_math/ChanTest/KlineBasicsSettledWitnesses.lean`：70 行
- 见证文件改动：仅将第 3 行由 `public import Chan.Proofs.Fm30SettledStmts` 改为 `public import Chan.Proofs.KlineBasicsSettled`，其余逐字节不变。
- 冻结件 SHA-256 核对：
  - 任务书 `L1-FM-30-settled.md`：`ed90e6cd5b2e63636064d17a6ae5ee5ff6ff0a031feed264e7178a94df2d8019`
  - `Fm30SettledFrozen.lean`：`2ae6643bd40e403b815bd04c9b42ef6e6c437ec01ce58777b3a64f1e6f7a57dc`
  - `Fm30SettledWitnesses.lean`：`b5451b9f87f3c39ed45abe186b9cc5a2fde988b419090c06d3cd6962b006e5de`
- 签名与公理核查：见 `verify_stmts.log`，4 条定理与读数定义的 `#check` 签名与冻结件逐行一致，全部 4 条定理与 4 条见证仅依赖标准公理，无 `sorryAx` 与禁用写法。

## 构建、环境与清理

- 依赖方式：在 OrbStack Linux 原生文件系统 `/var/tmp/fm-pre-w4-l1-fm30-settled/packages` 从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.3G）使用 `cp -a` 建立独占副本，并将 `formal_math/.lake/packages` 符号链接至该独占副本；经 `realpath` 与链接遍历核对均未指向金源。未从源码编译 Mathlib，未触碰共享主检出与金源。
- 全包构建：`LEAN_NUM_THREADS=4 lake build --wfail` 退出码 0（3866 个作业全部完成，日志见 `full-build.log`）。
- 磁盘空间日志：`space-mac.log`、`space-orb.log`。
- 清理：分支推送完成后，已恢复独占副本属主写权限并完整删除 `/var/tmp/fm-pre-w4-l1-fm30-settled`，日志见 `cleanup.log`。
