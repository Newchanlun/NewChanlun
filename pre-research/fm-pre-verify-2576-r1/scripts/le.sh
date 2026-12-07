#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/local-build:$PWD/orig:$(printf '%s:' "$PWD"/packages/*/.lake/build/lib/lean)"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
