#!/usr/bin/env bash
set -euo pipefail

export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/bin:/bin"
unset LEAN_SYSROOT
cd /var/tmp/fm-pre-w4-audit-verify-fm84/repo/formal_math

# 先构建相关已有模块（仅项目内）
lake build --offline --wfail \
  ChanTest.Closeout2322Regressions \
  ChanTest.Closeout2322Witnesses \
  ChanTest.Fm10dBaseRegressions \
  ChanTest.RhythmWitnesses \
  ChanTest.RhythmTimelineWitnesses \
  ChanTest.CleanSplitWitnesses \
  ChanTest.Fm2556NestedAndLimitsWitnesses \
  Chan.Audit.Math.LiteralRefutations \
  Chan.Defs.Signal.Rhythm \
  Chan.Defs.Signal.RhythmTimeline \
  Chan.Defs.Base.Fractal \
  Chan.Hypotheses.Dynamics \
  Chan.Defs.Level.Rule

cat <<'EOF' | lake env lean --stdin
import ChanTest.Closeout2322Regressions
import ChanTest.Closeout2322Witnesses
import ChanTest.Fm10dBaseRegressions
import ChanTest.RhythmWitnesses
import ChanTest.RhythmTimelineWitnesses
import ChanTest.CleanSplitWitnesses
import ChanTest.Fm2556NestedAndLimitsWitnesses
import Chan.Audit.Math.LiteralRefutations
import Chan.Defs.Signal.Rhythm
import Chan.Defs.Signal.RhythmTimeline
import Chan.Defs.Base.Fractal
import Chan.Hypotheses.Dynamics
import Chan.Defs.Level.Rule
import Chan.Proofs.CanonicalTowerExistence

#check @ChanTest.Closeout2322Regressions.Ties.w20
#check @ChanTest.Closeout2322Regressions.Ties.w21
#check @ChanTest.Fm10dBaseRegressions.baseLevel_atMost_segments
#check @Chan.Defs.Signal.constructionOutcome?
#check @Chan.Defs.Signal.rhythmAt?
#check @Chan.Defs.Signal.rhythmTimeline?
#check @Chan.Defs.Base.LocalFractal.range
#check @Chan.Defs.Base.fractalEdge
#check @ChanTest.RhythmWitnesses.handBoundaries
#check @ChanTest.RhythmTimelineWitnesses.overlap
#check @Chan.Hypotheses.LivenessHyp
#check @Chan.Hypotheses.DivReturnsToCenterHyp
#check @Chan.Defs.Level.InterfaceLaws
#check @Chan.Proofs.CanonicalTower.silentRule_interfaceLaws
#check @ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9
#check @ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13
#check @Chan.Proofs.CanonicalTower.canonicalUniqueSpec_vacuous_on_badRule
#check @Chan.Proofs.CanonicalTower.silentRule_canonicalUniqueSpec
#check @Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral
#check @Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal
#check @Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveLiteral
#check @Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral
#check @Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch
#check @ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines
#check @ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing
#check @ChanTest.Closeout2322Regressions.Paper.w22
#check @ChanTest.Closeout2322Regressions.Paper.w23_formation_deadline_separates
#check @ChanTest.Closeout2322Regressions.Paper.w23_global_unbounded_fails
#check @ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound
#check @ChanTest.Closeout2322Regressions.Paper.per_layer
#check @ChanTest.Closeout2322Regressions.Paper.no_uniform
#check @ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false
#check @ChanTest.Fm2556NestedAndLimitsWitnesses.wit_single_layer_liveness_t3_true_t2_false
#check @ChanTest.Fm2556NestedAndLimitsWitnesses.unboundedDepthUniform
EOF
