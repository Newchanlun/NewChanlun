#!/bin/zsh
set -eu
cd "${0:A:h}"
D=/Volumes/AgentStorage/fm-2753-r2
X=${X46_PARENT:-/Volumes/AgentStorage/fm-2756-b11c6-review.a2Es3a}
g=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/lib:${X46_OBJECTS:-$D/x46-signal-exit/obj}:$X/candidate:$X/candidate/pen:$X/candidate/center:${X46_PROJECT_LIBS:-$X/objects}:${MATHLIB_SEARCH_PATH:-${(j.:.)g}}"
exec "${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}" -j1 -M2200 -DautoImplicit=false -DwarningAsError=true "$@"
