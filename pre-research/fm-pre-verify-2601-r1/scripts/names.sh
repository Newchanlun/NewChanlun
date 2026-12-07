#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
W="$(pwd)"
orb bash -c '
set -eu
v=/var/tmp/fm-pre-verify-2601-r1
export LEAN_PATH="$v/verified/audited/.lake/build/lib/lean"
for p in "$v"/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
"$bin" --version
"$bin" "$1/scripts/Names.lean"
' _ "$W" > logs/names.log 2>&1
