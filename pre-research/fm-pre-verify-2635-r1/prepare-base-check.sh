set -eo pipefail
cd repo/formal_math
export FM_TMPDIR=/var/tmp/fm-pre-verify-2635-r1/tmp
source ../scripts/fm_env.sh
export LEAN_NUM_THREADS=4
lake build --wfail Chan.Audit.Separation.CenterChoice Chan.Proofs.DivergenceCloseout Chan.Proofs.PenStateMachine Chan.Proofs.RhythmBlindDraft Chan.Proofs.DirectionReadersStructure Chan.Proofs.SecondPointCandidatesMirror ChanExplore.Examples > /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1/base-candidate-build.log
