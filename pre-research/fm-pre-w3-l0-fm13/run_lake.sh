#!/usr/bin/env bash
set -euo pipefail
REPO=/Volumes/AgentStorage/fm/work/w3-fm13-proof
GOLD=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
TC="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
export PATH="$TC/bin:/usr/bin:/bin"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
unset LEAN_SYSROOT
exec bwrap \
  --dev-bind / / \
  --ro-bind "$GOLD" "$REPO/formal_math/.lake/packages" \
  --chdir "$REPO/formal_math" \
  -- "$@"
