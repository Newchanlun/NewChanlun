# FM-33（#2696）证明阶梯第一级续跑报告

本工位在远端分支 `proof/fm-w4-fm33` 头提交 `1e96d9c4ed0bc1a06bc587c6632a19a3858c27eb`（27/36）之上续跑，补齐剩余可证的 8 条定理，并对唯一不可证条目 `fm33_segmentTrace_main_confirmed_iff_has_successor` 在 Lean 4 内核中给出严格证否（无额外公理）。

## 交付摘要

- 分支：`proof/fm-w4-fm33`
- 基线：`df15b54b2ff28dc41614e80c141cd0f662aa8b10`
- 前一工位头提交：`1e96d9c4ed0bc1a06bc587c6632a19a3858c27eb`（27/36）
- 本工位提交：
  - `cdc5be89f8c23ee4a0fa8d050476086dd29767ab`：证明第 4b 项标准化断链与第 6 项内部极值（29/36）
  - `8b0ddbecdd4e135c2ee169b9f43eb2516434b0c3`：证明第 7 项合并级延迟撤销强形式与两条时钟无界定理（32/36）
  - `e17a2a25bb430e867c638d4c641eae5bce8df562`：证明第 7 项原始级延迟撤销强形式与两条时钟无界定理（35/36）
- 最终头提交：`e17a2a25bb430e867c638d4c641eae5bce8df562`
- 统计：36 条冻结陈述证出 35 条，1 条内核证否未入库；20 条冻结见证全部通过（20/20），见证文件逐字节未改。
- 入库文件行数：
  - `formal_math/Chan/Proofs/SegmentBasics.lean`：9319 行
  - `formal_math/ChanTest/SegmentBasicsWitnesses.lean`：582 行（SHA-256 `9478dc0b65b9d79a44a2a49f3d596aa464afdd8b76bc994cafc95731a1ab11e0`，未改任何一行）
- 全包 `LEAN_NUM_THREADS=4 lake build --wfail` 退出码：0（3988 jobs）
- 公理核查：35 条入库定理与 20 条见证全部仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound` 之子集），零 `sorryAx`。
- 依赖方式：只读绑定挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（`mount --bind` 加 `mount -o remount,ro,bind` 至 `formal_math/.lake/packages`），收尾已卸载并清理。

## 不可证报告：`fm33_segmentTrace_main_confirmed_iff_has_successor`

- 结论：陈述为假，已在 Lean 4 内核严格证否（见同目录 `refute_5b_main.lean`，定理 `refute_fm33_segmentTrace_main_confirmed_iff_has_successor` 仅依赖 `[propext, Classical.choice, Quot.sound]`）。按铁规第 2 条不改陈述、不放入库文件。
- 反例候选：`cand5b := pensFromVertsInt .up [0, 2, 1, 4, 2, 4, 1, 4, 4]`（共 8 笔，末笔为 `4 -> 4` 零长笔）。
- `decide +kernel` 核验结果：
  - `cand5b.IsChain penLinks` 为真；
  - `∀ d', penGeometry d' cand5b` 为真；
  - `(segmentTrace .main cand5b 0).length = 1`；
  - `((segmentTrace .main cand5b 0).head?.map (·.endedBy.isSome)) = some true`。
- 根因与卡住子目标：首段 `[0, 3)` 在第 5 笔经无缺口确认（`atTimeMain` 返回 `n = 3, r = .noGap, k = 2, extra = 0`），`tail` 为 `[(4, 2), (2, 4), (4, 1), (1, 4), (4, 4)]`（5 笔）；随后 `editConfirmOnce 2 tail` 将后三笔合并为单笔 `(4, 4)`（`h = 2`），剩下 `qs = [(4, 2), (2, 4), (4, 4)]`（3 笔）；对 `qs` 调 `segmentOfPens 3 none qs` 时因末笔为零长笔、不满足 `Segment.forward` 严格推进要求而返回 `none`，从而 `segmentTrace .main cand5b 0` 仅产出 1 段且该唯一段已确认却无后继段。证明正向时卡在 `segmentOfPens n none qs ≠ none`（具体到 `advances .down 4 4 = true`，即 `4 < 4` 不可证）。与非主配置第 5b 条一致，缺少 `hpos : ∀ p ∈ pens, p.range.lo < p.range.hi` 前提。前序反例先行与复核的非严格穷举只测到 7 笔与价位 `0..3`，未触及此 8 笔、价位 `0..4` 反例。
