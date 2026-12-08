# FM-21（#2649）证明阶梯第一级完成报告

基线提交：`10cd29857b1805699638177e05324c6cf152c2e5`
分支：`proof/fm-w4-fm21`
头提交：`6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd`

## 冻结件校验

* `pack/w4-stmts/Fm21Frozen.lean`（提交 `ea20edf92a9d14edf411a027c41653b8a537ed86`）：SHA-256 `c8d8468cfc1a19ed108a9b16cea6686b30225a3510600ac0f39eb3abc919548a`，核对一致。入库 `formal_math/Chan/Proofs/LevelTowerBasics.lean`（1177 行）。
* `pack/w4-stmts/Fm21Witnesses.lean`（提交 `ea20edf92a9d14edf411a027c41653b8a537ed86`）：SHA-256 `009eccdea7b00e7b8b0627f6fea61a598942c8ff74cf55c53abd952158858cb2`，核对一致。入库 `formal_math/ChanTest/LevelTowerWitnesses.lean`（339 行）。

## 逐条证明统计

8 条冻结定理全部证出（8/8），10 条见证全部通过（10/10），全包 `lake build --wfail` 退出 0（3956 jobs），公理审计全部仅依赖 Lean 标准公理（无 `sorryAx` 或自定义公理）。

| 定理名 | 结果 | 证明行数 | 第几轮 | 提交 SHA |
| :--- | :--- | ---: | ---: | :--- |
| `realized_stage_alternates_iff_odd_nonlast` | 证出 | 48 | 第 1 轮 | `6ab9a63baeaefb14eb906e08dd6bd6d98b8c53fd` |
| `valid_tower_threefold_and_base_width` | 证出 | 72 | 第 1 轮 | `13966217fa35e19a9f349ab29ded9454b9178c50` |
| `stage_segment_eq_direct_coarsen` | 证出 | 18 | 第 1 轮 | `e1c6029031adaea1979f50409e332ae3e237e5ce` |
| `local_canonical_restart_cuts_iff` | 证出 | 11 | 第 1 轮 | `5e7e154aef81682a829fa077b06c28fc1be9cd75` |
| `realized_stage_seam` | 证出 | 36 | 第 1 轮 | `cdf269fa22fd3257feff72aa495ad1efdf44199e` |
| `confirmed_present_cut_descends` | 证出 | 6 | 第 1 轮 | `ca7b01969f61145a3b4e7ad1164e27a8beb34559` |
| `parent_has_unique_rightmost_descendant` | 证出 | 23 | 第 1 轮 | `267b7f0f3f557609fae7e4094e855393c332ca6d` |
| `empty_canonical_iff_all_valid_empty` | 证出 | 88 | 第 1 轮 | `c0f1c3d484894112d0b243ea6e5e269754f92488` |

## 依赖与构建

在 OrbStack Linux（Ubuntu questing arm64，Lean 4.36.0）原生盘 `/var/tmp/fm-pre-w4-l1-fm21/repo` 中从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 使用 `cp -a` 派生独占副本至 `formal_math/.lake/packages`（未用 `mount --bind`，无 Mathlib 重编译）。
