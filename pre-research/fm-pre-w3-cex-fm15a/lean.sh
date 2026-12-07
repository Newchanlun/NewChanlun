#!/usr/bin/env bash
set -eu
task=$(cd "$(dirname "$0")" && pwd)
pkg="$task/build/formal_math/.lake/packages"
findmnt -rn -M "$pkg" -o VFS-OPTIONS | grep -qw ro
export FM_TMPDIR="$task/build/tmp"
source "$task/build/scripts/fm_env.sh" > "$task/build/environment.log"
out="$task/build/olean"
mkdir -p "$out/Chan/Defs/Alt"
export LEAN_PATH="$out"
for d in "$pkg"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$d"
done
exec lean "$@"
