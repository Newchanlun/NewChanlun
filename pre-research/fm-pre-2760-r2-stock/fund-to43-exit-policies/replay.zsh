#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
mkdir -p logs
./build.zsh
./use.zsh --run Run.lean | tee logs/local-replay.log
./check.zsh logs/local-replay.log
