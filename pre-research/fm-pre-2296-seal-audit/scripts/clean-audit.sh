#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$PWD" = /Volumes/AgentStorage/fm/work/fm-pre-2296-seal-audit
v=/var/tmp/fm-pre-2296-seal-audit-volume
mountinfo="$(orb findmnt -n --mountpoint "$v" -o TARGET,SOURCE,FSTYPE)"
printf '%s\n' "$mountinfo"
dev="$(orb findmnt -n --mountpoint "$v" -o SOURCE)"
case "$dev" in /dev/loop*) ;; *) exit 1;; esac
back="$(orb sudo -n losetup -n --raw --output BACK-FILE "$dev")"
test "$back" = "$PWD/native.ext4"
test "$(git -C checkout rev-parse HEAD)" = 2a84466a7c39fa2648c9824e885c6e912e8103cd
test -z "$(git -C checkout status --porcelain)"
orb sudo -n umount "$v"
orb rmdir "$v"
rm -- native.ext4
rm -rf -- checkout
test ! -e native.ext4 && test ! -e checkout && orb test ! -e "$v"
printf '独立检出、私有 ext4 卷、Orb 挂载点和构建产物已清除。\n'
