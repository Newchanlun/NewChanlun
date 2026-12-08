# FM-31（#2650）证明阶梯第一级报告

分支：`proof/fm-w4-fm31`
基线：`10cd29857b1805699638177e05324c6cf152c2e5`
头提交：`c17f1d275d11d0b90abeb2df2aa7538770f9dfef`
统计：18 条定理证出 18 条，12 条见证通过 12 条，全包 `lake build --wfail` 退出码 0。

## 入库文件

- `formal_math/Chan/Proofs/FractalBasics.lean`：839 行（SHA-256 `0feb48233074b87517848465a6fd67d4f9882b4cd537150ba47f499f43d863af`）
- `formal_math/ChanTest/FractalBasicsWitnesses.lean`：171 行（SHA-256 `69c451800dbcbff98f0495fbda27c98e57d934f3ffe1865b0e54eda0d68ae996`），仅改第 3 行，将 `public import Fm31Stmts` 改为 `public import Chan.Proofs.FractalBasics`。

## 逐条结果

| 定理名 | 结果 | 证明行数 | 第几轮 |
|---|---|---:|---:|
| `fm31_classifyTriple_eq_some_iff_shape` | 已证 | 24 | 1 |
| `fm31_classifyTriple_adjacent_unique_shape` | 已证 | 11 | 1 |
| `fm31_localFractal_extreme_in_range` | 已证 | 4 | 1 |
| `fm31_merged_hasCenter_causal_one` | 已证 | 2 | 1 |
| `fm31_merged_kind_causal_one` | 已证 | 2 | 1 |
| `fm31_merged_extreme_causal_one` | 已证 | 2 | 1 |
| `fm31_merged_output_append` | 已证 | 6 | 1 |
| `fm31_merged_countUpTo_causal_one` | 已证 | 16 | 1 |
| `fm31_raw_settled_hasCenter_causal_one` | 已证 | 12 | 1 |
| `fm31_raw_settled_kind_causal_one` | 已证 | 12 | 1 |
| `fm31_raw_settled_extreme_causal_one` | 已证 | 12 | 1 |
| `fm31_raw_output_unbounded` | 已证 | 52 | 1 |
| `fm31_raw_settled_countUpToEnd_causal_one` | 已证 | 11 | 1 |
| `fm31_merged_center_causal_one` | 已证 | 16 | 1 |
| `fm31_merged_scan_append_prefix` | 已证 | 2 | 1 |
| `fm31_raw_settled_fractal_at_rightEnd_causal_one` | 已证 | 31 | 1 |
| `fm31_raw_settled_scan_append_prefix` | 已证 | 3 | 1 |
| `fm31_localFractal_extreme_eq_endpoint` | 已证 | 15 | 1 |

## 依赖与核验

- 依赖方式：在 OrbStack 原生 btrfs 文件系统将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制为本任务独占副本 `/var/tmp/fm-pre-w4-l1-fm31/repo/formal_math/.lake/packages`，未挂载、未修改金源、未编译 Mathlib，构建完成后清理了本任务副本。
- 签名审计与内核定义等价检查全部通过，18 条定理与 12 条见证仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`），无 `sorryAx` 与禁用构造。
