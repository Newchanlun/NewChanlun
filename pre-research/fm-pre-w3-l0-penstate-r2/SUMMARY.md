# #2596 第一组第二轮证明工作记录（fm-pre-w3-l0-penstate-r2）

- 分支：`proof/fm-w3-pen-state-machine`
- 起始提交：`bb6892e259524f9fe5756dbc6ebe4738b96a4058`
- 结束提交：`1fa5d67b0600deba03d70e10d06611177896d3ac`
- 见证文件：`formal_math/ChanTest/PenTransitionCounterexamples.lean`（与冻结文件 `Fm2596PenR2Witnesses.lean` 逐字节一致，6/6 见证通过 `lake build --wfail ChanTest.PenTransitionCounterexamples`）
- 四条冻结定理（`formal_math/Chan/Proofs/PenStateMachine.lean`）：4/4 完整证出，全包 `LEAN_NUM_THREADS=4 lake build --wfail` 退出码 0（3804 jobs）

## 核心证明路径

1. 第一层（移植自 `pre-research/fm-pre-w3-cex-penstate-r2/` 的 `NormalizeFree`、`Provenance`、`Locality`，补齐 `extremeAt` 严格单调性、`validPenPair_left_crossing`、`scanLocalFractals_append_cases`、`validPenPair_append_iff` 与同余链）。
2. 第二至五层：在线折栈顶峰守恒与无旁路（`foldl_stepPivots_noBypass`）、首分型最优性（`foldl_stepPivots_hasBest_k0`）、右交叉蕴含（`validPenPair_right_crossing`）、追加末分型单步修补二分（`penRepair_on_append_z_cases`）。
3. 第六层：`validPenPair_bridge_left`、`validPenPair_pullback_left`、簇路径与簇下完备性（`foldl_stepPivots_clusterComplete`）、左影入簇（`inLeftShadow_reverse_mem_cluster`），闭合 `saturatePivots_last_mem_top_cluster_preferLater`。
4. 第七层：`validPenPair_bridge_left_or_better`、锁定前缀（`PrefixLocked`）、有界左影（`InLeftShadowBounded`）、栈底簇历史最优性（`foldl_stepPivots_bottomBestBefore`），闭合 `saturatePivots_last_mem_top_cluster_preferEarlier`。
5. 第八层：合流为 `saturatePivots_last_mem_top_cluster`，结合 `r5_saturatePivots_reaches_fixpoint`、`penRepair_preferLater_stay_z`、`penRepair_preferEarlier_first_hit_z` 证出 `tail_locality_normalized`，再经 `local_no_flip_to_forming` 直接闭合全部四条冻结定理。
