#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH=""
for p in /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages/*/.lake/build/lib/lean; do LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$p"; done
mods=$(cd base && find Chan ChanTest ChanChallenge ChanDyn ChanExplore Chan.lean ChanExplore.lean -name '*.lean' | sed -e 's/\.lean$//' -e 's,/,.,g')
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" --threads=2 --run scripts/ProofBodies.lean "$PWD/build/base-lib" "$PWD/build/candidate-lib" $mods
