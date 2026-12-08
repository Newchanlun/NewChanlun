# FM-22（#2667）证明阶梯第一级报告

目标票：`Newchanlun/NewChanlun#2667`（FM-22，M7 默认九段进位规则）
基线提交：`93e86d558563463f1765b880ae1eb91b454ee6b6`
工作分支：`proof/fm-w4-fm22`
头提交：`0ea1c74b5e0a2a1d342458cad709e995d244d78d`

## 冻结件核验

- 任务书 `pack/w4-stmts/briefs/L1-FM-22.md`（提交 `eb698823a0fdb28e5ac53cd50d7c71f83025c188`）：SHA-256 `1a7d97f46e40c41c02714d6b549fa974ae8b2a2b047a663f7efb7c43fbf38742`（一致）
- `pack/w4-stmts/Fm22Frozen.lean`（提交 `19a8e0ebc4cf50d0b35d5f28e90d15f86a6b9a4d`）：SHA-256 `e4bd960c50a37c774b2a58c53f17d6b97398edf95117ca96cd0bc83e7f524394`（一致）
- `pack/w4-stmts/Fm22Witnesses.lean`（提交 `19a8e0ebc4cf50d0b35d5f28e90d15f86a6b9a4d`）：SHA-256 `092caeb91f69ffcfeab6effcab121ef537a3cb560c0b56ce9604c0595935f63e`（一致）
- `pack/w4-stmts/Fm22BoundaryWitnesses.lean`（提交 `19a8e0ebc4cf50d0b35d5f28e90d15f86a6b9a4d`）：SHA-256 `f8d235e95072b959df35de41e492712af135bb659b693e46b00a79fbb7f33330`（一致）

## 逐条证明结果

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|---|---|---:|---:|
| 1 | `carryNine_carryBounded` | 证出 | 37 | 1 |
| 2 | `carryNine_default_carryBounded` | 证出 | 1 | 1 |
| 3 | `firstBreakOrExpand_true_eq_departureIndex` | 证出 | 131 | 1 |
| 4 | `firstOnlineBreakOrExpand_true_eq_departureIndex` | 证出 | 171 | 1 |
| 5 | `firstBreakOrExpand_false_eq_true_of_zigzag` | 证出 | 39 | 1 |
| 6 | `earlyTimingPullback_implies_third_and_zZone_expansion` | 证出 | 63 | 1 |
| 7 | `carryNine_upgrade_cases` | 证出 | 43 | 1 |
| 8 | `standardUp_not_upgrade` | 证出 | 72 | 1 |
| 9 | `standardUp_zZone_separated_and_default_ordinary` | 证出 | 52 | 1 |
| 10 | `carryNine_depthShiftAgreement` | 证出 | 3 | 1 |
| 11 | `carryNine_depthShiftRank` | 证出 | 3 | 1 |
| 12 | `carryNine_local_canonical_restart_cuts_iff` | 证出 | 1 | 1 |

统计：12 条一般陈述证出 12 条，未证出 0 条；8 条具体见证过 8 条，3 条边界见证过 3 条。所有 12 条定理与 11 条见证均已通过公理检查，仅依赖标准公理，无 `sorryAx` 与 `Lean.ofReduceBool`。

## 三个入库文件

- `formal_math/Chan/Proofs/CarryNineBasics.lean`：1800 行（SHA-256 `d7aa6c5bd8e3c714ae32d50b10f1a7f09b7477c74633e60efd5a23fe80c67261`）
- `formal_math/ChanTest/CarryNineWitnesses.lean`：142 行（SHA-256 `092caeb91f69ffcfeab6effcab121ef537a3cb560c0b56ce9604c0595935f63e`）
- `formal_math/ChanTest/CarryNineBoundaryWitnesses.lean`：77 行（SHA-256 `f8d235e95072b959df35de41e492712af135bb659b693e46b00a79fbb7f33330`）

两份见证文件改动说明：`Fm22Witnesses.lean` 原文仅导入 `Chan.Defs.Level.CarryNine` 与 `Chan.Defs.Level.TrendType`，不含 `Fm22Stmts` 导入行，入库为 `CarryNineWitnesses.lean` 时未改动任何一行；`Fm22BoundaryWitnesses.lean` 原文仅导入 `Chan.Defs.Alt.Zigzag` 与 `Chan.Defs.Level.CarryNine`，入库为 `CarryNineBoundaryWitnesses.lean` 时未改动任何一行。两份文件与冻结件逐字节相同。

## 分支提交清单

1. `a43d6924d6bfe60a2dc7031b71763a3001fbfe74` `proof(formal_math): #2667 证毕任意参数档延伸界 carryNine_carryBounded 并入库两份见证`
2. `0d777571b240f4da0fbd2391c3f1fa02c7f425f3` `proof(formal_math): #2667 证毕默认档延伸界 carryNine_default_carryBounded`
3. `0ade031c857f8236bcb73ea69aaa4c68caaaf8a2` `proof(formal_math): #2667 证毕离线扫描器与离开下标一致 firstBreakOrExpand_true_eq_departureIndex`
4. `fc0ffee3105d9f34fe88500245a3c8df1cfd2c2f` `proof(formal_math): #2667 证毕在线扫描器与离开下标一致 firstOnlineBreakOrExpand_true_eq_departureIndex`
5. `4c39ab4163c43b438d190256544fb3b0e297079c` `proof(formal_math): #2667 证毕折线上扫描器两档一致 firstBreakOrExpand_false_eq_true_of_zigzag`
6. `42594a608abbffbb31cb1dfa1937821c51da75ed` `proof(formal_math): #2667 证毕途径二蕴含第三类事件与外缘扩展 earlyTimingPullback_implies_third_and_zZone_expansion`
7. `303602198e33c2566c93718f29202123dcbfa5ce` `proof(formal_math): #2667 证毕升级分流定理 carryNine_upgrade_cases`
8. `b282d3845e0d4aaa37988073d8a5d35b88695d89` `proof(formal_math): #2667 证毕标准上涨折线不判升级 standardUp_not_upgrade`
9. `359a7b2cd8b0e86aa64fa31c0ef047bb04f5ea11` `proof(formal_math): #2667 证毕标准上涨折线外缘分离与默认普通块 standardUp_zZone_separated_and_default_ordinary`
10. `21290314ba1a3bf4295092644338c627ecbc2ac4` `proof(formal_math): #2667 证毕塔的层深评分与确认一致 carryNine_depthShiftAgreement`
11. `5d6f99e76df038544c34b22bef0e9d4ba37722b0` `proof(formal_math): #2667 证毕塔的层深评分平移一致 carryNine_depthShiftRank`
12. `0ea1c74b5e0a2a1d342458cad709e995d244d78d` `proof(formal_math): #2667 默认九段进位规则的延伸界、扫描器与离开下标、途径二、标准上涨折线、塔的移位（补齐 carryNine_local_canonical_restart_cuts_iff）`

## 编译与环境

- 依赖方式：在 OrbStack Linux 中以 `mount --bind` 加 `mount -o remount,ro,bind` 将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读挂载至 `/var/tmp/fm-pre-w4-l1-fm22/repo/formal_math/.lake/packages`，未复制副本，未重编 Mathlib，收尾已卸载并核验零残余挂载后删除工作目录。
- 宿主机 `df -h`（开工前）：`/` 可用 51Gi（使用率 24%，`/System/Volumes/Data` 已用 830Gi 使用率 95%）；`/Volumes/AgentStorage` 总 931Gi 已用 906Gi 可用 25Gi（使用率 98%）；`/Users/silencehan/OrbStack` 总 113Gi 已用 65Gi 可用 48Gi（使用率 58%）。
- OrbStack `df -h`（开工前）：`/`（`/dev/vdb1`）总 114G 已用 65G 可用 49G（使用率 58%）；`/tmp` 可用 13G。
- 全包 `lake build --wfail` 退出码：0（3972 jobs，零警告零错误，耗时 1 分 41 秒，`LEAN_NUM_THREADS=4`）。
- 推送验证：`origin/proof/fm-w4-fm22` 指向 `0ea1c74b5e0a2a1d342458cad709e995d244d78d`。
