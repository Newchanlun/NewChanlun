#!/bin/sh
set -eu
cd "$(dirname "$0")"
root="$PWD"
export TMPDIR="$root/scratch" GIT_OPTIONAL_LOCKS=0
lake="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake"
cd NEW4
exec /usr/bin/sandbox-exec -f "$root/build.sb" "$lake" "$@"
