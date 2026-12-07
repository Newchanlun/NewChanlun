#!/bin/bash
set -eu
v=/var/tmp/fm-pre-verify-2610-r1
P="$v/verified/audited/.lake/build/lib/lean"
for d in "$v"/packages/*/.lake/build/lib/lean; do P="$P:$d"; done
export LEAN_PATH="$P"
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$1"
