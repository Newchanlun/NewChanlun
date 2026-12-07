#!/bin/bash
set -eu
base=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$base/build/formal_math"
tool="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for p in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
exec "$tool" "$@"
