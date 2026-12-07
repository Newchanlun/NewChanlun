#!/bin/bash
set -eu
d=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r6
pkgs=/Volumes/AgentStorage/fm/tmp/verify-2600-r6-packages
clone=/Volumes/AgentStorage/fm/work/verify-2600-r6
ram=/var/tmp/verify-2600-r6-ram
test -s "$d/comment-url.txt"
test "$(realpath "$pkgs")" = "$pkgs"
test "$(realpath "$clone")" = "$clone"
orb -u root umount "$ram"
orb -u root rmdir "$ram"
find "$pkgs" -type d -exec chmod u+w {} +
rm -rf "$pkgs"
rm -rf "$clone"
test ! -e "$pkgs"
test ! -e "$clone"
orb test ! -e "$ram"
printf '本轮依赖副本与独立克隆已清理，内存盘已卸载。\n'
