#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
mode=$1
export LEAN_PATH="$PWD/build/auditor-lib:$PWD/build/$mode-lib"
for p in /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
mods=$(cd "$mode" && find Chan ChanTest ChanChallenge ChanDyn ChanExplore Chan.lean ChanExplore.lean -name '*.lean' | sed -e 's/\.lean$//' -e 's,/,.,g')
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" --threads=2 --run scripts/env.lean $mods > "build/$mode-env.jsonl"
