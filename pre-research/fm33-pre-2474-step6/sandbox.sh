#!/bin/bash
set -eu
ROOT="/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step6"
WORKDIR="$1"
shift
cd "$WORKDIR"
export TMPDIR="$ROOT/tmp/"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
exec sandbox-exec -p '(version 1)(allow default)(deny file-write* (subpath "/Volumes/AgentStorage/fm"))(deny file-write* (subpath "/Users/silencehan/Projects/NewChanlun"))(deny file-write* (subpath "/Users/silencehan/.sandcastle-host"))(allow file-write* (subpath "/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step6"))' "$@"
