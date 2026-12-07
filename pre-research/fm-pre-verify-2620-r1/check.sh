#!/usr/bin/env bash
set -euo pipefail
src=/var/tmp/verify-2620-r1/formal_math
cd "$src"
m="$src/.lake/packages"
mkdir -p "$m"
sudo -n mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$m"
trap 'sudo -n umount "$m"' EXIT
sudo -n mount -o remount,ro,bind "$m"
findmnt -n -o OPTIONS -M "$m" | grep -w ro
export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
lean --version
python3 "$1/build.py" "$1/${2:-Check.lean}"
