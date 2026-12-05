#!/bin/bash
set -eu
cd "$(dirname "$0")"
W="$PWD"
BASE=/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4
export LEAN_NUM_THREADS=1 TMPDIR="$W/scratch"
mkdir -p "$TMPDIR" build/ChanExplore
export LEAN_PATH="$W/build:$(cd "$BASE" && lake env printenv LEAN_PATH)"
LEAN="$(cd "$BASE" && elan which lean)"
exec "$LEAN" -j1 -DwarningAsError=true -DautoImplicit=false "$@"
