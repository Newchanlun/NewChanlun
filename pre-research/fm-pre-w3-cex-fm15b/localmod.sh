#!/bin/bash
set -eu
source "$(dirname "$0")/lean_env.sh"
findmnt -rn -M "$PRJ/.lake/packages" -o VFS-OPTIONS | grep -qw ro
cp "$ROOT/$1.lean" "$1.lean"
lean -o ".lake/build/lib/lean/$1.olean" "$1.lean"
