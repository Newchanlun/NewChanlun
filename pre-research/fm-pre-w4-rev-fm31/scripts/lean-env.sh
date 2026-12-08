#!/bin/bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-rev-fm31
cd "$task/baseline/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for p in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  test -d "$p" || continue
  LEAN_PATH="$LEAN_PATH:$p"
done
exec "$@"
