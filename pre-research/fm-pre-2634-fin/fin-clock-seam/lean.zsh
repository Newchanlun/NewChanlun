#!/bin/zsh
set -eu
cd ${0:A:h}
root=${NEWCHANLUN_CACHE:-/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src}
packages=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/build:$root/formal_lab/.lake/build/lib/lean:$root/formal_math/.lake/build/lib/lean:${MATHLIB_SEARCH_PATH:-${(j.:.)packages}}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
exec lean -j1 -DautoImplicit=false -DwarningAsError=true -R . "$@"
