#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
shared=/Volumes/AgentStorage/fm/tmp/fm-pre-canonical-tower-top0/NEW4
export LEAN_PATH="$shared/.lake/build/lib/lean"
for p in "$shared"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
export TMPDIR="$PWD"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
