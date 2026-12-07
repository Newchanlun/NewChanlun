#!/bin/bash
set -eu -o pipefail
gh api repos/Newchanlun/NewChanlun/tarball/ed7c3de40132e1849169253e815ece6bcf7fbf2a | tar -xz --strip-components 1 --include '*/formal_math/*' --include '*/scripts/fm_env.sh' --include '*/docs/chanlun/text/blog/108-第108课.md' -f -
cp ../fm-pre-w3-sm3-review/{lake.sh,mount.sh,compile.sh} .
mkdir -p tmp
cp F.lean formal_math/Chan/Defs/Signal/RhythmTimeline.lean
orb -u root bash mount.sh
orb bash lake.sh build --wfail Chan.Defs.Signal.RhythmTimeline Chan.Proofs.RhythmBasics ChanTest.RhythmWitnesses > build.log 2>&1
