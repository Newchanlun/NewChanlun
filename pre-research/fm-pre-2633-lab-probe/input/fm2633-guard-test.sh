#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
export FM_SYSROOT FM_REAL_LEAN="$root/lean.real"
FM_SYSROOT=$(lean --print-prefix)
touch "$FM_REAL_LEAN"
args=(--unshare-net --die-with-parent --ro-bind / / --dev-bind /dev /dev --proc /proc --bind "$root" "$root" --ro-bind "$FM_SYSROOT/bin/lean" "$FM_REAL_LEAN" --ro-bind "$root/input/guard-lean.sh" "$FM_SYSROOT/bin/lean" --chdir "$PWD")
bwrap "${args[@]}" "$FM_SYSROOT/bin/lean" --version
bwrap "${args[@]}" findmnt -no TARGET,VFS-OPTIONS --target /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
bwrap "${args[@]}" findmnt -no TARGET,VFS-OPTIONS --target "$root"
