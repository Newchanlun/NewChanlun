#!/bin/zsh
set -eu
cd ${0:A:h}
base=/Volumes/AgentStorage/fm-2753-r2
root=${NEWCHANLUN_CACHE:-$base/review-fin-call-replication-port.MFgFAS/src}
pkg=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/build:${FROZEN_PATH-$base/fin-confirmed-tick/build:$base/fin-frozen-reach/build:$base/fin-confirmed-repeat/build:$base/review-fin-clock-m6.oaDrNY/build}:$root/formal_lab/.lake/build/lib/lean:$root/formal_math/.lake/build/lib/lean:${MATHLIB_SEARCH_PATH:-${(j.:.)pkg}}"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 TMPDIR="$PWD/tmp"
exec lean -j1 -DautoImplicit=false -DwarningAsError=true -R "${LEAN_SRC_ROOT:-.}" "$@"
