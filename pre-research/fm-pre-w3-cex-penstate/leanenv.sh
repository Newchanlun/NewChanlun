#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/build/formal_math"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/bin:/bin"
base=$PWD/.lake/build/lib/lean
mkdir -p "$base"
export LEAN_PATH="$base"
for p in .lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$PWD/$p"; done
export TMPDIR="$PWD/.lake/tmp"
mkdir -p "$TMPDIR"
exec "$@"
