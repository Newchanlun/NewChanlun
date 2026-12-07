#!/usr/bin/env bash
set -eo pipefail
export FM_TMPDIR="$PWD/lean-tmp"
source scripts/fm_env.sh
DST="$PWD/formal_math/.lake/packages"
findmnt -rn -M "$DST" -o OPTIONS | grep -qw ro
export LEAN_PATH="$PWD/formal_math/.lake/build/lib/lean"
for p in "$DST"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
exec "$@"
