import Chan.Audit.Math.MainlinePenRefutations
import Chan.Audit.Math.LiteralRefutations
import ChanTest.Fm10dBaseRegressions
import ChanTest.Fm10dBaseRegressionsB
import ChanTest.Closeout2321Regressions

#check @Chan.Audit.Literal.b7_penDecompUniqueLiteral
#check @Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral
#check @Chan.Defs.Base.ValidPenDecomp
#check @Chan.Defs.Base.parsePens
#check @Chan.Defs.Base.penOnlineState
#check @Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some
#check @ChanTest.Fm10dBaseRegressions.w7c
#check @ChanTest.Closeout2321Regressions.w7c
#check @Chan.Defs.Base.klineNormalize
#check @Chan.Defs.Alt.Dir.up
#check @Chan.Audit.Math.MainlinePenRefutations.mkZRaw
#check @ChanTest.Fm10dBaseRegressionsB.f6
#check @Chan.Audit.Math.MainlinePenRefutations.exW7c
#check @Chan.Defs.Base.IsInclusionFree
#check @Chan.Audit.Math.MainlinePenRefutations.exF6
#check @Chan.Defs.Base.scanLocalFractals
#check @Chan.Defs.Base.oldPenRule
#check @Chan.Audit.Math.MainlinePenRefutations.w7c_two_valid_pen_decomps
#check @Chan.Audit.Math.MainlinePenRefutations.f6_sameStart_two_valid_pen_decomps
#check @Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6
#check @Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral
#check @ChanTest.Fm10dBaseRegressions.w8a
#check @ChanTest.Closeout2321Regressions.w8a
#check @ChanTest.Fm10dBaseRegressionsB.w8c
#check @Chan.Audit.Math.MainlinePenRefutations.exW8a
#check @Chan.Defs.Base.PenTiePolicy.preferEarlier
#check @Chan.Audit.Math.MainlinePenRefutations.exW8c
#check List (Chan.Defs.Order.Bar Int)
#check Chan.Defs.Base.ValidPenDecomp Chan.Defs.Base.oldPenRule
#check ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral
#check (some ⟨Chan.Defs.Alt.Dir.up, Chan.Defs.Base.PenPhase.extending⟩ : Option Chan.Defs.Base.PenOnlineState)
#check @Chan.Audit.Literal.b36_standAboveEdgeEnsuresPenBeforeFailureLiteral
#check @Chan.Audit.Literal.b38_centerTheorem2ExhaustiveSameLevelDecompLiteral
#check @Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal
#check @Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch
