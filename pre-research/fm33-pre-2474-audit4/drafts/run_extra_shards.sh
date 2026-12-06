#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
# 已在原进程计算的向上 0 起点不重复分派。其余按首方向与起点互斥分片。
mkdir -p logs/shards
printf '%s\n' 'down 3' 'up 1' 'down 2' 'up 2' 'down 1' 'up 3' 'down 0' |
  xargs -P 4 -n 2 sh -ec 'nice -n 12 ./run.sh lake env lean -j1 --run ../drafts/Extra.lean part "$1" "$2" >"logs/shards/$1-$2.log" 2>&1' _
