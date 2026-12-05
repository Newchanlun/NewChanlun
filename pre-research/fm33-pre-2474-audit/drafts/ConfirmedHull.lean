import ChanTest.Table2474Lesson79
open Chan.Defs.Base FM33.Table2474 FM33.Table2474.Lesson79
def actualSecond (rows : List (FM33.Absorb.Row ℚ)) :=
  rows[1]?.bind (inspectRow q79_upper)
def upperExpected : Option SegExtremaInfo :=
  some ⟨3, 8, .up, some .noGap, 4, 11, 4, 12, 4, 11, true, false⟩
theorem confirmed79Hull :
    actualSecond (FM33.Absorb.B.traceB q79_upper 0) = upperExpected ∧
    actualSecond (FM33.Combo.traceB81 q79_upper 0) = upperExpected := by decide +kernel
#print axioms confirmed79Hull
