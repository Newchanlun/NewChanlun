#!/bin/bash
set -eu
test -f /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2600-r4/COMMENT.md
ram=/var/tmp/verify-2600-r4-ram
pkgs=/Volumes/AgentStorage/fm/tmp/verify-2600-r4-packages
repo=/Volumes/AgentStorage/fm/work/verify-2600-r4
orb -u root umount "$ram"
orb -u root rmdir "$ram"
find "$pkgs" -type d -exec chmod u+w {} +
rm -rf "$pkgs"
rm -rf "$repo"
test ! -e "$pkgs"
test ! -e "$repo"
orb test ! -e "$ram"
printf '本轮内存盘已卸载，本轮独占依赖副本及独立克隆已删除。\n'

