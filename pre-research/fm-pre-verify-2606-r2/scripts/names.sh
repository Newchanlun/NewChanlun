#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
orb bash -eu -c '
v=/var/tmp/fm-pre-verify-2606-r2-560ae8a6
export LEAN_PATH="$v/gate/audited/.lake/build/lib/lean"
for d in "$v"/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
"$lean" --version
"$lean" "$1/scripts/Names.lean"
' _ "$PWD" >logs/names.log 2>&1
echo 0 >logs/names-exit.txt
