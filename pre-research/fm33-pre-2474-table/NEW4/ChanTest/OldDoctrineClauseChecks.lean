import ChanExplore.Candidates2474
import ChanTest.ClosedFixtures

namespace FM33.Table2474.ClauseChecks

open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474

-- 逐条核对旧教义 `FM33.OldDoctrine` 对 `xianduan.md` 各条文的忠实度（均由内核 `decide +kernel` 认证）

/-- §7.1 第 1 条（KILLED_BY_NEW_EXTREME）：c 在原方向严格越过 P（8 > 7），候选作废且不复活。 -/
theorem clause_7_1_1_killed :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 8, 1]) 0 = [(0, 5, none)] := by decide +kernel

/-- §7.1 第 1、3 条（OPEN_AT_PREFIX_END + 转折点窗成员）：c=[4,6] ⊂ b=[3,7] 记为窗成员，
b 区间不动；后续 d=[3,5] 未严格破 b.low=3，故不确认（对照 M4b 会合并 b+c=[4,7] 并于 d 确认）。 -/
theorem clause_7_1_3_window_member :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 6, 4, 5, 3]) 0 = [(0, 7, none)] ∧
    runC4 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 6, 4, 5, 3]) 0 = [(0, 3, some .noGap), (3, 8, none)] := by
  decide +kernel

/-- §7.1 第 2 条（转折点前后两元素不做包含，R1）：b=[1,7] ⊃ a=[2,4] 且 b.hi=7 > 4，
不与 a 合并，随后 c=[0,5] 破 b.low=1 确认段终于顶点 3。 -/
theorem clause_7_1_2_boundary_no_inclusion :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 1, 5, 0]) 0 =
      [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

/-- §7.1 第 4 条（第一种情况 P 侧并列，先破判据直接裁决）：c=[1,7] 与 b=[3,7] 高点相等、低点严格破 3，
旧教义确认段终于 3（纯分型 / M4b 均不认该并列笔为顶分型右元素）。 -/
theorem clause_7_1_4_case1_tie :
    runC8 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 7, 1]) 0 =
      [(0, 3, some .noGap), (3, 6, none)] ∧
    runC4 (FM33.Eval.fromDir .up [0, 4, 2, 7, 3, 7, 1]) 0 = [(0, 5, none)] := by decide +kernel

/-- §7.1 第 4 条（#1493 裁定 2，有缺口 c ⊂ b 按方向性合并且代表笔保持 b）：
a=[1,2]，b=[5,9]（笔 3，有缺口），c=[6,8] ⊂ b（笔 5）并入 b 成 [6,9] 且代表笔仍为 3，
随后 d=[4,7]（笔 7）形成顶分型且第二特征序列成底分型，故段终于原顶点 3（而非 5）。 -/
theorem clause_7_1_4_gap_merge_keep_b :
    runC8 (FM33.Eval.fromDir .up [0, 2, 1, 9, 5, 8, 6, 7, 4, 6, 5, 8]) 0 =
      [(0, 3, some .secondFractal), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

/-- §7.1 第 8 条（同段候选按序判定，未决第二种候选封段）：
顶点 3 为有缺口第二种候选且第二序列至末笔仍 OPEN，顶点 7 虽满足第一种情况无缺口顶分型，
旧教义在顶点 3 处封段，不确认 0→7（对照按确认时刻取的 M4b / 组合候选确认 0→7）。 -/
theorem clause_7_1_8_open_case2_blocks :
    let ps := FM33.Eval.fromDir .up [0, 2, 1, 9, 5, 7, 4, 8, 3, 6, 2]
    runC8 ps 0 = [(0, 9, none)] ∧
    runC8b ps 0 = [(0, 9, none)] ∧
    runC4 ps 0 = [(0, 7, some .noGap), (7, 10, none)] ∧
    runC7 ps 0 = [(0, 7, some .noGap), (7, 10, none)] := by decide +kernel

end FM33.Table2474.ClauseChecks
