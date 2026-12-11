#!/bin/zsh
set -eu
cd "${0:A:h}"
./use.zsh --run Scan.lean "$@"
./use.zsh --run Replay.lean
