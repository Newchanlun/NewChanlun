set -eu
W=/Volumes/AgentStorage/fm/work/verify-2617-r1/formal_math
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2617-r1
cd "$W"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4
export TMPDIR="$D/tmp"
mkdir -p "$TMPDIR" .lake/packages
sudo -n mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$W/.lake/packages"
sudo -n mount -o remount,ro,bind "$W/.lake/packages"
findmnt -no TARGET,VFS-OPTIONS -T "$W/.lake/packages"
lean --version
lake build --wfail Chan.Proofs.AltBasics Chan.Proofs.SmallModelSegs Chan.Proofs.PenStateMachine Chan.Proofs.RhythmBasics Chan.Proofs.RhythmBlindDraft ChanTest.PenStateMachineWitnesses ChanTest.PenTransitionCounterexamples ChanTest.RhythmWitnesses > "$D/build.log" 2>&1

