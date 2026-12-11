#!/bin/zsh
set -eu
here=${0:A:h}
cd "$here"
base=${X46_PARENT:-/Volumes/AgentStorage/fm-2756-b11c6-review.a2Es3a}
g=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="${X46_OBJ:-$here/obj}:$base/candidate:$base/candidate/pen:$base/candidate/center:${X46_PROJECT_LIBS:-$base/objects}:${X46_MATHLIB:-${(j.:.)g}}"
mkdir -p "${X46_OBJ:-$here/obj}/X46"
exec "${X46_LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}" -j1 -M2200 -DautoImplicit=false -DwarningAsError=true "$@"
