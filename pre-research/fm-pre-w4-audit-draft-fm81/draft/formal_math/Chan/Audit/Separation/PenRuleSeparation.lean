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

end Chan.Audit.Separation.PenRuleSeparation
