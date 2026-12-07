#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$PWD" = /Volumes/AgentStorage/fm/work/fm-pre-verify-2601-r3
v=/var/tmp/fm-pre-verify-2601-r3
orb chmod -R u+rwX "$v"
orb rm -rf "$v"
orb test ! -e "$v"
rm -rf ./src
test ! -e ./src
echo '私有检出、依赖副本与编译产物均已删除'
