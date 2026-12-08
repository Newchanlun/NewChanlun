# FM-30（#2623）证明阶梯第一级报告

## 1. 环境与基线

- 仓库：`Newchanlun/NewChanlun`
- 分支：`proof/fm-w4-fm30-kline-basics`
- 基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`（已验证为 `HEAD` 祖先）
- 头提交：`6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8`
- 编译环境：OrbStack Linux aarch64，Lean 4.36.0（提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`），Lake 5.0.0
- 依赖方式：Orb 原生 Btrfs 文件系统上的独占副本 `/var/tmp/fm-pre-w4-l1-fm30/repo/formal_math/.lake/packages`（只读权限，未挂载或软链回只读金源，未触发任何 Mathlib 编译）
- 全包构建：`LEAN_NUM_THREADS=4 lake build --wfail` 退出码 `0`（3858 个作业全部通过，用时 1 分 34 秒）
- 开工前 `df -h`：
  - macOS `/`：926 GiB，可用 36 GiB（31%）
  - macOS `/Volumes/AgentStorage`：931 GiB，可用 20 GiB（98%）
  - OrbStack `/`（`/dev/vdb1`）：113 GiB，可用 34 GiB（70%）

## 2. 冻结件核对

- 任务书 `pack/w4-stmts/briefs/L1-FM-30.md`（提交 `84b2f53cee5d9f301bcb68baaf25ba631c13a0fd`）：SHA-256 `49e71684e7ae8c8e5a13c136959ca7719322876227547337dbbe4097d96c3390`（一致）
- `pack/w4-stmts/Fm30Frozen.lean`（提交 `b9e3b7021380d5efcda86039c6e0eb5e1bd2f971`）：SHA-256 `a9256678f82d7efe70725d4b9cebe795f323a55d20070bcdce845c81afa42a2f`（一致）
- `pack/w4-stmts/Fm30Witnesses.lean`（提交 `b9e3b7021380d5efcda86039c6e0eb5e1bd2f971`）：SHA-256 `be6bcecd6959184fb058b5c5f081c61c306b69c2a0b07e6a821e95803e0b9423`（一致）
- 29 个公开声明（2 个辅助定义与 27 条定理）的精化签名（含宇宙参数与绑定元）与冻结件逐条完全一致；6 条判例均以 `decide +kernel` 过内核；公理检查仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`），无 `sorryAx` 与禁用词。

## 3. 入库文件与行数

- `formal_math/Chan/Proofs/KlineBasics.lean`：844 行
- `formal_math/ChanTest/KlineBasicsWitnesses.lean`：83 行

## 4. 逐条结果（27 条定理 + 6 条判例）

| 序号 | 定理名 | 结果 | 证明行数 | 轮次 |
|---:|---|---|---:|---:|
| 1 | `klineNormalize_inclusionFree` | 证出 | 3 | 第 1 轮 |
| 2 | `klineNormalize_adjacent_strict` | 证出 | 6 | 第 1 轮 |
| 3 | `not_hasInclusion_iff_strict` | 证出 | 12 | 第 1 轮 |
| 4 | `klineNormalize_singleton` | 证出 | 1 | 第 1 轮 |
| 5 | `klineNormalize_of_inclusionFree` | 证出 | 4 | 第 1 轮 |
| 6 | `klineNormalize_idempotent_range` | 证出 | 4 | 第 1 轮 |
| 7 | `klineNormalize_length_eq_iff` | 证出 | 13 | 第 1 轮 |
| 8 | `klineNormalize_eq_nil_iff` | 证出 | 11 | 第 1 轮 |
| 9 | `klineNormalize_length_le` | 证出 | 5 | 第 1 轮 |
| 10 | `klineNormalize_rawCount_sum` | 证出 | 5 | 第 1 轮 |
| 11 | `klineNormalize_source_chain` | 证出 | 4 | 第 1 轮 |
| 12 | `klineNormalize_head_source` | 证出 | 9 | 第 1 轮 |
| 13 | `klineNormalize_getLast_source` | 证出 | 9 | 第 1 轮 |
| 14 | `klineNormalize_lowAt` | 证出 | 8 | 第 1 轮 |
| 15 | `klineNormalize_highAt` | 证出 | 8 | 第 1 轮 |
| 16 | `klineNormalize_range_within_raw_hull` | 证出 | 5 | 第 1 轮 |
| 17 | `klineNormalize_snoc_nil` | 证出 | 1 | 第 1 轮 |
| 18 | `klineNormalize_snoc_of_inclusion` | 证出 | 21 | 第 1 轮 |
| 19 | `klineNormalize_snoc_of_not_inclusion` | 证出 | 17 | 第 1 轮 |
| 20 | `klineNormalize_dropLast_prefix` | 证出 | 11 | 第 1 轮 |
| 21 | `klineNormalize_length_mono` | 证出 | 11 | 第 1 轮 |
| 22 | `klineNormalize_append_last_source_first` | 证出 | 20 | 第 1 轮 |
| 23 | `klineNormalize_policy_irrelevant` | 证出 | 1 | 第 1 轮 |
| 24 | `hasInclusion_mapBarEmb` | 证出 | 1 | 第 1 轮 |
| 25 | `mergePair_mapEmb` | 证出 | 1 | 第 1 轮 |
| 26 | `klineNormalize_mapEmb` | 证出 | 4 | 第 1 轮 |
| 27 | `isInclusionFree_mapMergedBar_iff` | 证出 | 1 | 第 1 轮 |

6 条判例（`swallowA_drops_unique_high`、`swallowB_drops_unique_high`、`policy_matters_on_first_inclusion`、`append_rewrites_last_only`、`inclusion_not_transitive`、`quantizer_does_not_commute`）均以 `decide +kernel` 通过（6/6）。
