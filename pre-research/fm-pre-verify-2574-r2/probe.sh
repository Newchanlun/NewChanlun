#!/bin/bash
set -eu
cd "$(dirname "$0")"
p="$PWD/packages"
export LEAN_PATH="/tmp/fm-pre-verify-2574-r2-private/audited/.lake/build/lib/lean:$(printf '%s:' "$p"/*/.lake/build/lib/lean)"
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" 对象.lean
