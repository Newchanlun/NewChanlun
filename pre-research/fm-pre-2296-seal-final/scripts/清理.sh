#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$PWD" = /Volumes/AgentStorage/fm/work/fm-pre-2296-seal-final
v=/var/tmp/fm-pre-2296-seal-final
test "$(git -C checkout rev-parse HEAD)" = dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
test -z "$(git -C checkout status --porcelain)"
test -s logs/gate-exit.txt
dev="$(orb findmnt -n --mountpoint "$v/volume" -o SOURCE)"
case "$dev" in /dev/loop*) ;; *) exit 1;; esac
test "$(orb sudo -n losetup -n --raw --output BACK-FILE "$dev")" = "$v/native.ext4"
orb sudo -n umount "$v/volume"
orb rmdir "$v/volume"
orb rm -- "$v/native.ext4"
orb rmdir "$v"
rm -rf -- checkout
test ! -e checkout && orb test ! -e "$v"
printf '独立检出、依赖副本、闸门构建产物、独占卷和挂载目录均已清除。\n'
