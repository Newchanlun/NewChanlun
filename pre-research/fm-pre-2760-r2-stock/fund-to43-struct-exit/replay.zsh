#!/bin/zsh
set -eu
cd "${0:A:h}"
./build.zsh
./use.zsh --run Verify.lean
