#!/usr/bin/env bash
set -eu
W=/Volumes/AgentStorage/fm/work/fm-pre-verify-2595-r1
V=/var/tmp/fm-pre-verify-2595-r1-volume
test "$(git -C "$W/checkout" rev-parse HEAD)" = 479b57481a69ea784588d961b18328f45a7d0bcf
test "$(orb findmnt -n -o TARGET -T "$V")" = "$V"
orb sudo -n umount "$V"
orb rmdir "$V"
rm "$W/native.ext4"
rm -rf "$W/checkout"
test ! -e "$W/checkout" && test ! -e "$W/native.ext4" && orb test ! -e "$V"
