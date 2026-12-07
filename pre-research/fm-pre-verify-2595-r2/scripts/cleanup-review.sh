#!/usr/bin/env bash
set -eu
W=/Volumes/AgentStorage/fm/work/fm-pre-verify-2595-r2
V=/var/tmp/fm-pre-verify-2595-r2-volume
test "$(git -C "$W/checkout" rev-parse HEAD)" = f12173c5a9f0aa27ffb5ec7b0b103cffc6950402
test "$(orb findmnt -n -o TARGET -T "$V")" = "$V"
orb sudo -n umount "$V"
orb rmdir "$V"
rm "$W/native.ext4"
rm -rf "$W/checkout"
test ! -e "$W/checkout" && test ! -e "$W/native.ext4" && orb test ! -e "$V"
