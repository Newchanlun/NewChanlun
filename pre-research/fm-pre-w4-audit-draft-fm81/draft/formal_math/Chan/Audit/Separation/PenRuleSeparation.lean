module

public import Chan.Defs.Base.Pen
public import Chan.Audit.Literal.PenAndSegment

/-!
# B-7：同一行情上的新笔与老笔（#2627）

用同一份整数原始 K 线核验主干与字面层。主干的区间包含处理负责选择实际极值下标。
-/

@[expose] public section

namespace Chan.Audit.Separation.PenRuleSeparation

open Chan.Defs.Base Chan.Defs.Order Chan.Audit.Literal

def raw : List (Bar Int) :=
  ([2, 0, 2, 2, 3, 5, 4] : List Int).map fun x => ⟨x, x, le_refl _⟩

def merged := klineNormalize ⟨.up⟩ raw

def rawLiteral : List KBar :=
  raw.map fun b => ⟨b.lo, b.hi⟩

/-- B-7：七根变六根，底顶极值原始下标为 1、5。主干新笔产出一笔，老笔及六单位规则均为空。
不比较两套笔之间的选链或破平，也不替字面层六根规则背书。 -/
theorem mainline_old_new_pen :
    merged.length = 6 ∧
    (scanLocalFractals merged).map (·.extremeAt) = [1, 5] ∧
    (parsePens newPenRule merged).map
      (fun p => (p.start.pivot.extremeAt, p.stop.pivot.extremeAt)) = [(1, 5)] ∧
    (parsePens oldPenRule merged).length = 0 ∧
    (parsePens sixBarPenRule merged).length = 0 := by
  decide +kernel

/-- B-7：同一原始行情在字面模型中也是新笔成立、老笔不成立；这里只比较这两个谓词。 -/
theorem literal_old_new_pen :
    b7_newPenFromBars rawLiteral ∧ ¬ b7_oldPenFromBars rawLiteral := by
  decide +kernel

/-- B-7：以上原始行情给出锁定字面存在命题的见证。 -/
theorem b7_oldNewPenRuleSeparated_witness : b7_oldNewPenRuleSeparated :=
  ⟨rawLiteral, literal_old_new_pen⟩

/-- B-7：这七根原始 K 线满足字面层六根版本，但主干六单位规则不成笔。
两个接口数的分别是整张输入与极值端点之间，故不能将它们当作同一谓词使用。 -/
theorem six_bar_carrier_difference :
    b7_lesson106PenFromBars rawLiteral ∧ (parsePens sixBarPenRule merged).length = 0 :=
  ⟨by decide, mainline_old_new_pen.2.2.2.2⟩

/-- P1-2 的两条原始点价行情走同一主干消包含入口。 -/
def planBars (xs : List Int) : List (Bar Int) :=
  xs.map fun x => ⟨x, x, le_refl _⟩

/-- B-7、附录 P1-2：六根原始点价在字面层通过整列六根检验，
但主干六单位规则在该点价序列上没有成笔。 -/
theorem plan_p1_2_six_raw_bars_not_six_between_extrema :
    let bars := planBars [1, 0, 1, 0, 1, 0]
    let main := klineNormalize ⟨.up⟩ bars
    bars.length = 6 ∧ main.length = 6 ∧
    b7_lesson106PenFromBars (bars.map fun b => ⟨b.lo, b.hi⟩) ∧
    (parsePens sixBarPenRule main).length = 0 := by
  decide +kernel

/-- B-7、附录 P1-2：七根输入合并成六根；新笔和老笔在主干及字面层均分离。
这是与六根窗口读法不同的行情及观察量。 -/
theorem plan_p1_2_merged_six_new_not_old :
    let bars := planBars [1, 0, 1, 1, 0, 1, 0]
    let main := klineNormalize ⟨.up⟩ bars
    let lit := bars.map fun b : Bar Int => (⟨b.lo, b.hi⟩ : KBar)
    main.length = 6 ∧
    (parsePens newPenRule main).map (fun p => (p.start.pivot.extremeAt, p.stop.pivot.extremeAt)) =
      [(1, 5)] ∧
    (parsePens oldPenRule main).length = 0 ∧
    b7_newPenFromBars lit ∧ ¬ b7_oldPenFromBars lit := by
  decide +kernel

end Chan.Audit.Separation.PenRuleSeparation
