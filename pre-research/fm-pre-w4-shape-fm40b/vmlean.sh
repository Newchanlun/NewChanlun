#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
cd "$root/repo/formal_math"
findmnt -n -o OPTIONS --mountpoint "$PWD/.lake/packages" | grep -Eq '(^|,)ro(,|$)'
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_PATH="$root:$PWD/.lake/build/lib/lean"
for p in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
exec "$@"
