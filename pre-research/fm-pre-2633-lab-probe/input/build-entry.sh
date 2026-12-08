#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4 GIT_TERMINAL_PROMPT=0
export FM_SYSROOT
FM_SYSROOT=$(lean --print-prefix)
export FM_REAL_LEAN="$root/lean-runtime/bin/lean"
mkdir -p "$root/lean-runtime/bin"
for name in lib src include share; do
    [[ -d "$FM_SYSROOT/$name" ]] && ln -sfn "$FM_SYSROOT/$name" "$root/lean-runtime/$name"
done
touch "$FM_REAL_LEAN"
mkdir -p "$root/guard-bin" "$root/measure" "$root/variants"
ln -sf "$root/input/guard-git.sh" "$root/guard-bin/git"
exec python3 -I "$root/input/build.py" "$@"
