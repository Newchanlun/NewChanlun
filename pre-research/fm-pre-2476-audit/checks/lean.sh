#!/bin/bash
set -eu
cd "$(dirname "$0")/../NEW4"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake" env lean -j2 "$@"
