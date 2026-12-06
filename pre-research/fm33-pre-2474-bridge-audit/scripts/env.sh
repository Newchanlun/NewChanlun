#!/bin/bash
set -eu
A="$(cd "$(dirname "$0")/.." && pwd)"
P=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
export TMPDIR="$A/tmp" LEAN_NUM_THREADS=3 PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_PATH="$A/build/lib"
for d in "$P"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
cd "$A/build/src"
exec sandbox-exec -p "(version 1)(allow default)(deny file-write* (subpath \"/Volumes/AgentStorage/fm\"))(deny file-write* (subpath \"/Users/silencehan/Projects/NewChanlun\"))(deny file-write* (subpath \"/Users/silencehan/.sandcastle-host\"))(allow file-write* (subpath \"$A\"))" "$@"
