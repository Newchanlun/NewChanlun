#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="/tmp/fm-pre-verify-2576-r2/audited/.lake/build/lib/lean:$(printf '%s:' "$PWD"/packages/*/.lake/build/lib/lean)"
for name in check_docrefs check_shortrefs 边界; do
  src="作者记录/scripts/$name.lean"; if [ "$name" = 边界 ]; then src="scripts/边界.lean"; fi
  orb env "LEAN_PATH=$LEAN_PATH" /home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean "$PWD/$src" > "logs/$name.log" 2>&1
  printf '%s: 退出码 0\n' "$name"
done
