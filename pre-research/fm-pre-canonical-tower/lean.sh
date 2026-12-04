#!/bin/bash
set -eu
cd "$(dirname "$0")/NEW4"
shared=/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/work_NEW4
diff -qr Chan/Defs "$shared/Chan/Defs" >/dev/null
export LEAN_PATH="$shared/.lake/build/lib/lean:$PWD"
for p in "$shared"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
