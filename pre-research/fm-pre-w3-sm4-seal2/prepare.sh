#!/bin/bash
set -eu -o pipefail
root=/Users/silencehan/Projects/NewChanlun
base=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7
old=../fm-pre-w3-sm4-review
git -C "$root" ls-tree "$base" formal_math
git -C "$root" archive "$base" formal_math scripts/fm_env.sh | tar -xf -
cp -R "$old/formal_math/.lake" formal_math/
cp "$old/formal_math/ChanTest/RhythmTimelineWitnesses.lean" formal_math/ChanTest/
cp "$old/formal_math/Extra.lean" formal_math/
cp RhythmTimelineF4.lean formal_math/Chan/Defs/Signal/RhythmTimeline.lean
cp Fm2596TimelineStmts4.lean formal_math/
cp "$old/lake.sh" "$old/mount.sh" .
mkdir -p tmp
