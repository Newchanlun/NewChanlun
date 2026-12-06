#!/bin/bash
set -eu
cd "$(dirname "$0")/build/formal_math/verification/auditor"
export TMPDIR="$PWD/../../../../tmp/"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
exec sandbox-exec -p '(version 1)(allow default)(deny file-write* (subpath "/Volumes/AgentStorage/fm"))(deny file-write* (subpath "/Users/silencehan/Projects/NewChanlun"))(allow file-write* (subpath "/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-audit5"))' "$@"
