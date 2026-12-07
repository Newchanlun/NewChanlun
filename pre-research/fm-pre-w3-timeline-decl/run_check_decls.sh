#!/usr/bin/env bash
set -euo pipefail

WORKDIR="$1"
PACKAGES="$2"
LEAN_FILE="$3"

TC="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0"
LEAN_PATH="$WORKDIR/audited/.lake/build/lib/lean"
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
  LEAN_PATH="$LEAN_PATH:$PACKAGES/$pkg/.lake/build/lib/lean"
done

LEAN_PATH="$LEAN_PATH" LEAN_SYSROOT="$TC" "$TC/bin/lean" "$LEAN_FILE"
