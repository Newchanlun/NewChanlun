#!/bin/bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD/local-build"
for d in /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
for f in 作者_check_axioms 作者_check_docrefs 作者_check_numbers 核算; do
 "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$f.lean" > "$f.复核.log" || exit 1
done
