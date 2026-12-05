import ChanTest.Table2474Input
import ChanTest.ClosedFixtures

namespace FM33.Table2474.DivWitnesses

open Chan.Defs.Base Chan.Defs.Alt FM33.Table2474

/-- 候选 4（M4b）与候选 7（组合候选）最短分歧见证（价位 0 至 5，9 笔，n ≤ 8 零分歧）。 -/
def w47 : List Int := [0, 1, 0, 3, 2, 3, 0, 2, 1, 4]

/-- 候选 4、7 与候选 8（旧教义）最短分歧见证（价位 0 至 5，6 笔，n ≤ 5 零分歧；P 侧并列触发 §7.1 第 4 条）。 -/
def w48 : List Int := [0, 1, 0, 2, 1, 2, 0]

/-- 旧教义含/不含 G-4 缺口封闭（8 vs 8b）最短分歧见证（价位 0 至 5，6 笔，n ≤ 5 零分歧）。 -/
def w88b : List Int := [0, 1, 0, 4, 2, 3, 0]

theorem witness_4_7_bare :
    let ps := FM33.Eval.fromDir .up w47
    ps.length = 9 ∧ FM33.Eval.loyal w47 ps = true ∧
    runC4 ps 0 = [(0, 9, none)] ∧
    runC7 ps 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC4 ps 0 ≠ runC7 ps 0 := by decide +kernel

theorem witness_4_8_bare :
    let ps := FM33.Eval.fromDir .up w48
    ps.length = 6 ∧ FM33.Eval.loyal w48 ps = true ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC4 ps 0 ≠ runC8 ps 0 := by decide +kernel

theorem witness_7_8_bare :
    let ps := FM33.Eval.fromDir .up w48
    ps.length = 6 ∧ FM33.Eval.loyal w48 ps = true ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC7 ps 0 ≠ runC8 ps 0 := by decide +kernel

theorem witness_4_7_8b_bare :
    let ps := FM33.Eval.fromDir .up w48
    ps.length = 6 ∧ FM33.Eval.loyal w48 ps = true ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8b ps 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

theorem witness_8_8b_bare :
    let ps := FM33.Eval.fromDir .up w88b
    ps.length = 6 ∧ FM33.Eval.loyal w88b ps = true ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC8b ps 0 = [(0, 5, none)] ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 ≠ runC8b ps 0 := by decide +kernel

-- 同步在真实 K 线解析管线（klineNormalize ⟨.up⟩ + parsePens oldPenRule）上内核复核三条最短见证
theorem witness_4_7_real :
    let ps := pensOfRat (toRatList w47)
    penSummaryRat ps = expectedSummaryRat .up (toRatList w47) ∧
    runC4 ps 0 = [(0, 9, none)] ∧
    runC7 ps 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by
  decide +kernel

theorem witness_4_8_real :
    let ps := pensOfRat (toRatList w48)
    penSummaryRat ps = expectedSummaryRat .up (toRatList w48) ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC8b ps 0 = [(0, 3, some .noGap), (3, 6, none)] := by
  decide +kernel

theorem witness_8_8b_real :
    let ps := pensOfRat (toRatList w88b)
    penSummaryRat ps = expectedSummaryRat .up (toRatList w88b) ∧
    runC8 ps 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC8b ps 0 = [(0, 5, none)] ∧
    runC4 ps 0 = [(0, 5, none)] ∧
    runC7 ps 0 = [(0, 5, none)] := by
  decide +kernel

end FM33.Table2474.DivWitnesses
