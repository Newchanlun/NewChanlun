# FM-30（#2623）最小确认延迟：证明阶梯第一级报告

## 结论

4 条冻结陈述全部证出，4 条冻结见证全部通过内核检查，无 `sorry`，无禁用公理或禁用战术，无未证出项。

## 逐条结果

| 定理名 | 结果 | 证明行数 | 轮次 |
|---|---|---:|---:|
| `fm30DelayOwnerAt_causal_zero` | 证出 | 67 | 第 1 轮 |
| `fm30DelayRangeAt_unbounded` | 证出 | 44 | 第 1 轮 |
| `fm30DelaySpanAt_unbounded` | 证出 | 17 | 第 1 轮 |
| `fm30DelayOutputCount_unbounded` | 证出 | 25 | 第 1 轮 |

说明：证明行数按各定理 `:= by` 之后的证明体行数统计。模块另含 4 条 `private` 辅助引理（`source_last_lt_of_chain_append` 23 行、`findIdx?_append_cons_of_all_false` 11 行、`exists_lt_of_nontrivial` 5 行、`klineNormalize_replicate_succ` 28 行）。

见证逐条通过（4/4）：`fm30Delay_range_rewrite_witness`、`fm30Delay_span_rewrite_witness`、`fm30Delay_count_growth_witness`、`fm30Delay_owner_zero_witness`。

公理核验（[audit.log](audit.log)）：上述 4 条定理与 4 条见证均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 冻结件与入库文件核验

- 任务书 `pack/w4-stmts/briefs/L1-FM-30-delay.md`（提交 `9df919752e05f6b4fb8375391d0c2ac240eb76d9`）：SHA-256 `0e40d6060dcc7484551e477d2fd9285839457aef62ab869f221399924720c7c1`，核对一致。
- 冻结陈述 `pack/w4-stmts/Fm30DelayFrozen.lean`（提交 `52d11a5c4f5a09d74bf3814d62913ed932c5b9e0`）：SHA-256 `df3c838f6b95c91353d074db38aac66edfe1c4e6c8e69ed0f0cd7d3a0125febc`，核对一致。入库为 `formal_math/Chan/Proofs/KlineBasicsDelay.lean`（281 行，SHA-256 `0f57422a36e39c56653242b802ba3588ee1ea34da36255aeddeb61dcc54e074e`）。
- 冻结见证 `pack/w4-stmts/Fm30DelayWitnesses.lean`（提交 `52d11a5c4f5a09d74bf3814d62913ed932c5b9e0`）：SHA-256 `cbb72769e487d2563d8196e92c953db28d6fb60b3889e0d1c257a59b2ec67c18`，核对一致。入库为 `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`（64 行，SHA-256 `c9ab13db7bd4771bc159aec6bb9c0568a6338e816de6127bf25cebcd324d5ce9`）。
- 见证文件改动：仅将第 3 行 `public import Fm30DelayStmts` 改为 `public import Chan.Proofs.KlineBasicsDelay`，其余逐字未改。

## 分支与提交

- 基线：`proof/fm-w4-fm30-kline-basics` 头提交 `6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8`
- 分支：`proof/fm-w4-fm30-delay`
- 头提交：`9b1485cd636c019c196054e8e16142b9d6965c49`
- 提交链（由旧到新）：
  1. `d5057666e2d97675314a7dd00c9cf57dc39a7a83`：完成 `fm30DelayOwnerAt_causal_zero`
  2. `b3b6df02474511175cda1a0a557da97dc552c4d2`：完成 `fm30DelayRangeAt_unbounded`
  3. `69adc735e78b7f89b453c674159ea0f383848325`：完成 `fm30DelaySpanAt_unbounded`
  4. `6232c87a58a7a330b9024d34fd51d98dadd92d5c`：完成 `fm30DelayOutputCount_unbounded`
  5. `9b1485cd636c019c196054e8e16142b9d6965c49`：入库 `formal_math/ChanTest/KlineBasicsDelayWitnesses.lean`

## 环境、依赖与构建

- 运行环境：OrbStack Linux（Ubuntu questing arm64），Lean 4.36.0，Lake 5.0.0-src+611c117。
- 磁盘快照：开工 Mac 数据卷可用 61 GiB，`/Volumes/AgentStorage` 可用 19 GiB，OrbStack 原生卷可用 58 G（详见 [df-mac.log](df-mac.log) 与 [df-orb.log](df-orb.log)）。
- 依赖方式：在 OrbStack 原生文件系统 `/var/tmp/fm-pre-w4-l1-fm30-delay/NewChanlun/formal_math/.lake/packages` 从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制独占只读副本（普通构建方式），核验 `realpath` 均落在任务目录且无指回金源的链接，全程未编译 Mathlib，未写依赖目录。
- 全包构建：`LEAN_NUM_THREADS=4 lake build --wfail`，共 3862 个作业全部通过，退出码 0，日志见 [lake-build-full.log](lake-build-full.log)。
- 收尾清理：远端分支推送核验后，已删除 OrbStack 内任务独占目录 `/var/tmp/fm-pre-w4-l1-fm30-delay`（含独占依赖副本）；共享主检出未作任何写操作。
