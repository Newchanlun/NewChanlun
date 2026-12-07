#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
W=$PWD
test "$W" = /Volumes/AgentStorage/fm/work/fm-pre-verify-2606-r2
test -d src/.git
V=/var/tmp/fm-pre-verify-2606-r2-560ae8a6
orb chmod -R u+rwX "$V"
orb rm -rf "$V"
orb test ! -e "$V"
rm -rf "$W/src"
test ! -e "$W/src"
echo '独立检出、依赖副本与构建产物均已删除。'
