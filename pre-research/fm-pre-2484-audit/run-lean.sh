#!/bin/bash
set -eu
A=$(cd "$(dirname "$0")" && pwd)
export TMPDIR="$A/build/work/tmp"
export LEAN_PATH="$A/build/work/out"
for p in /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
cd "$A"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" --threads=2 -DwarningAsError=true -DautoImplicit=false "$@"
