import Chan.Audit.Math.LiteralRefutations

open Chan.Audit.Literal Chan.Audit.Math.LiteralRefutations

private def c : List KBar := [⟨25,35⟩, ⟨24,34⟩, ⟨23,33⟩]
private def f : List KBar := [⟨22,32⟩, ⟨21,31⟩, ⟨15,29⟩, ⟨0,25⟩]
private def suffix36 : List KBar :=
  (mergeBarsDirectional true ([b36K1, b36K2, b36K3] ++ c ++
    b36_takeThroughFirstBreak b36K2.lo f)).drop 3

example : b36_closedPostStandFailureTraceBool b36K1 b36K2 b36K3 c f = true ∧
    suffix36.length = 7 ∧ b6_containsTopFractal suffix36 = false := by decide
example : ¬ b36_standAboveEdgeEnsuresPenBeforeFailureLiteral := by
  intro h
  exact absurd (h b36K1 b36K2 b36K3 c f (by decide)) (by decide)

private def tr : B38SequentialCentersTrace :=
  { b38TraceSameLevel with
    bridgeSegs := [⟨.down,20,14,14,20⟩, ⟨.up,14,24,14,24⟩]
    c2Seg1 := ⟨.down,24,12,12,24⟩
    c2Seg2 := ⟨.up,12,22,12,22⟩
    c2Seg3 := ⟨.down,22,15,15,22⟩
    c2 := ⟨1,5,8,12,15,22,24⟩ }

example : b38_validSameLevelDecompChain tr ∧
    ¬ (b38_centerRelDownLiteral tr.c1 tr.c2 ∨
       b38_centerRelUpLiteral tr.c1 tr.c2 ∨
       b38_centerRelHigherLiteral tr.c1 tr.c2) := by decide
example : ¬ b38_centerTheorem2ExhaustiveSameLevelDecompLiteral := by
  intro h
  exact absurd (h tr (by decide)) (by decide)

private def z₁ : DirectedSeg := ⟨.up,10,20,8,30⟩
private def m : DirectedSeg := ⟨.down,20,14,14,20⟩
private def z₂ : DirectedSeg := ⟨.up,14,22,12,28⟩
example : b38_centerMatchesThreeSegs ⟨1,0,3,8,14,20,30⟩ z₁ m z₂ ∧
    ¬ b38_centerMatchesThreeSegs ⟨1,0,3,8,12,28,30⟩ z₁ m z₂ := by decide

example : b2_reply019NoBoundaryOnlyOverlapLiteral →
    b2_reply019ConnectedThreeAlwaysOverlapLiteral := by
  intro h a b c habc
  exact Int.le_of_lt (h a b c habc)

example : ¬ b2_tripleStrictOverlap b2OverlapSegA.toRange
    b2OverlapSegB.toRange b2OverlapSegC.toRange := by decide
