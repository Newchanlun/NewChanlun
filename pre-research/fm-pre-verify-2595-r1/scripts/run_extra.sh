#!/usr/bin/env bash
set -eu
W=/Volumes/AgentStorage/fm/work/fm-pre-verify-2595-r1
V=/var/tmp/fm-pre-verify-2595-r1-volume
cat "$W"/scripts/{counterexamples,extra}.lean > "$V/Review.lean"
P="$V/gate/audited/.lake/build/lib/lean"
for d in "$V"/packages/*/.lake/build/lib/lean; do if test -d "$d"; then P="$P:$d"; fi; done
export LEAN_PATH="$P"
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
"$LEAN" --version
"$LEAN" "$V/Review.lean"
