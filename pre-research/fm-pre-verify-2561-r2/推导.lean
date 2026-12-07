import Chan.Audit.Math.LiteralRefutations
open Chan.Audit.Literal Chan.Audit.Math.LiteralRefutations

example : ¬ b36_standAboveEdgeEnsuresPenBeforeFailureLiteral := by
  intro h
  obtain ⟨hpre, _, hfalse⟩ := b36_longWitness_no_top_fractal
  have htrue := h b36K1 b36K2 b36K3 b36ConfirmBarsLong b36FollowUpLong hpre
  exact Bool.noConfusion (hfalse.symm.trans htrue)

example : ¬ b38_centerTheorem2ExhaustiveSameLevelDecompLiteral := by
  intro h
  obtain ⟨hpre, hnone⟩ := b38_sameLevelDistinct_no_branch
  exact hnone (h b38TraceSameLevelDistinct hpre)
private def c : List KBar := [⟨25,35⟩, ⟨24,34⟩, ⟨23,33⟩]
private def f : List KBar := [⟨22,32⟩, ⟨21,31⟩, ⟨15,29⟩, ⟨0,25⟩]
private def tr : B38SequentialCentersTrace :=
  { b38TraceSameLevel with
    bridgeSegs := [⟨.down,20,14,14,20⟩, ⟨.up,14,24,14,24⟩]
    c2Seg1 := ⟨.down,24,12,12,24⟩
    c2Seg2 := ⟨.up,12,22,12,22⟩
    c2Seg3 := ⟨.down,22,15,15,22⟩
    c2 := ⟨1,5,8,12,15,22,24⟩ }

example : b36ConfirmBarsLong = c := rfl
example : b36FollowUpLong = f := rfl
example : b38TraceSameLevelDistinct = tr := rfl
