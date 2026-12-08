#!/bin/bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-cex-fm30-delay
art=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay
cd "$task/repo"
export FM_TMPDIR="$task/tmp"
source scripts/fm_env.sh
set -u
lake --version
cd formal_math
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  test -d "$lib"
  LEAN_PATH="$LEAN_PATH:$lib"
done
if [[ "${1:-}" = deps ]]; then
  exec python3 "$art/compile.py"
fi
lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"
