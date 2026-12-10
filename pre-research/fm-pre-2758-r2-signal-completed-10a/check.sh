#!/bin/bash
set -eu
cd "$(dirname "$0")"
m="${SIGNAL_MATH_LAKE:-/var/tmp/fm-pre-2634-trend-type-layer/repo/formal_math/.lake}"
d="$m/build/lib/lean"
for p in "$m"/packages/*/.lake/build/lib/lean; do d="$d:$p"; done
export LEAN_PATH="$PWD:$d"
lean="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
exec "$lean" -j1 -DautoImplicit=false -DwarningAsError=true "$@"
