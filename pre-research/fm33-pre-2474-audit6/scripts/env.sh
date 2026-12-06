#!/bin/bash
set -eu
A="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export TMPDIR="$A/tmp/"
export LEAN_NUM_THREADS=3
cd "$1"; shift
exec sandbox-exec -p "(version 1)(allow default)(deny file-write* (subpath \"/Volumes/AgentStorage/fm\") (subpath \"/Users/silencehan/Projects/NewChanlun\") (subpath \"/Users/silencehan/.sandcastle-host\"))(allow file-write* (subpath \"$A\"))" "$@"
