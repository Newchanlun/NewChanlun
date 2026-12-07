#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
V=/var/tmp/fm-pre-2597-audit-native
orb cp "$1.lean" "$V/src/"
orb bash -c 'cd "$1/src"; export LEAN_PATH=$PWD; for d in "$1"/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done; "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true -o "$3.olean" "$3.lean"' _ "$V" "$PWD" "$1" >"logs/$1.log" 2>&1
