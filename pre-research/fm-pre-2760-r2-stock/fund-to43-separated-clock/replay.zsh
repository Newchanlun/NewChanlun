#!/bin/zsh
set -eu
cd "${0:A:h}"
./use.zsh --run SepState.lean
./use.zsh --run SepReplay.lean "$@"
