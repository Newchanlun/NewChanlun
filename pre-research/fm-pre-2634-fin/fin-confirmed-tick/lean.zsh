#!/bin/zsh
set -eu
cd ${0:A:h}
root=${NEWCHANLUN_CACHE:-/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src}
prior=${CLOCK_SEAM_BUILD:-/Volumes/AgentStorage/fm-2753-r2/review-fin-clock-m6.oaDrNY/build}
packages=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
mkdir -p tmp
export TMPDIR="$PWD/tmp"
overlays=${FIN_OVERLAYS-${REACH_BUILD:-/Volumes/AgentStorage/fm-2753-r2/fin-frozen-reach/build}:${FRAME_BUILD:-/Volumes/AgentStorage/fm-2753-r2/fin-confirmed-repeat/build}:$prior:${SESSION_BUILD:-/Volumes/AgentStorage/fm-2753-r2/fin-session-trend/build}}
export LEAN_PATH="$PWD/build:${overlays:+$overlays:}$root/formal_lab/.lake/build/lib/lean:$root/formal_math/.lake/build/lib/lean:${MATHLIB_SEARCH_PATH:-${(j.:.)packages}}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
exec lean -j1 -DautoImplicit=false -DwarningAsError=true -R . "$@"
