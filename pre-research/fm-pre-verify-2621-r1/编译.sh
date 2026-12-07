#!/bin/bash
set -euo pipefail
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2621-r1
cd /var/tmp/verify-2621-r1/formal_math
export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
m="$PWD/.lake/packages"
mkdir -p "$m"
sudo -n mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$m"
trap 'sudo -n umount "$m"' EXIT
sudo -n mount -o remount,ro,bind "$m"
findmnt -n -o OPTIONS -M "$m" | grep -w ro
lean --version
if [ "$1" = build ]; then
  lake build --wfail Chan.Proofs.RhythmTimelineBasics ChanTest.RhythmTimelineWitnesses
else
  lean_file="$D/$1"
  lake env lean "$lean_file"
fi
