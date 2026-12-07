#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$(tail -1 paths.txt)"
cd formal_math
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"

