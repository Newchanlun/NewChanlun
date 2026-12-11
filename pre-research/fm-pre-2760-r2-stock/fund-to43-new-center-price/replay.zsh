#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
mkdir -p logs
./build.zsh
./use.zsh --run Replay.lean "$@" | tee logs/local-replay.log
