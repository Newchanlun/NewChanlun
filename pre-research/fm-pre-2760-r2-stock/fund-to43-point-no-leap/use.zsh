#!/bin/zsh
set -eu
cd "${0:A:h}"
d=/Volumes/AgentStorage/fm-2753-r2
x=${X46_PARENT:-/Volumes/AgentStorage/fm-2756-b11c6-review.a2Es3a}
g=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/lib:${SEP_LIB:-$d/fund-to43-separated-clock/lib}:${NEW_LIB:-$d/fund-to43-new-center-price/lib}:${POLICIES_LIB:-$d/fund-to43-exit-policies/lib}:${TO43_LIB:-$d/fund-to43-struct-exit/lib}:${X46_OBJECTS:-$d/x46-signal-exit/obj}:$x/candidate:$x/candidate/pen:$x/candidate/center:${X46_PROJECT_LIBS:-$x/objects}:${MATHLIB_SEARCH_PATH:-${(j.:.)g}}"
exec "${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}" -j1 -M2200 -DautoImplicit=false -DwarningAsError=true "$@"
