#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-audit-draft-fm83
source=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
localdeps="$task/repo/formal_math/.lake/packages"
cd "$task"
test ! -L "$localdeps"
if test -d "$localdeps" && ! mountpoint -q "$localdeps"; then
  find "$localdeps" -type d -exec chmod u+w {} +
  rm -rf -- "$localdeps"
fi
mkdir -p "$localdeps"
if ! mountpoint -q "$localdeps"; then
  sudo -n mount --bind "$source" "$localdeps"
  if ! sudo -n mount -o remount,bind,ro "$localdeps"; then
    sudo -n umount "$localdeps"
    exit 1
  fi
fi
findmnt -n -o TARGET,OPTIONS --mountpoint "$localdeps"
findmnt -n -o OPTIONS --mountpoint "$localdeps" | grep -Eq '(^|,)ro(,|$)'
test -f "$localdeps/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean"
df -h "$task"

