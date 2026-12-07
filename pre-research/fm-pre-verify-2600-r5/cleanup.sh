#!/bin/bash
set -eu
d=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r5
ram=/var/tmp/verify-2600-r5-ram
pkgs=/Volumes/AgentStorage/fm/tmp/verify-2600-r5-packages
clone=/Volumes/AgentStorage/fm/work/verify-2600-r5
test -f "$d/lean-summary.log"
test -f "$d/audit.log"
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
printf '本轮依赖副本、克隆已删除；内存盘已卸载。\n'

