#!/bin/zsh
set -eu
cd "${0:A:h}"
mkdir -p lib
./use.zsh --version
./use.zsh -o lib/PointPath.olean PointPath.lean
./use.zsh -o lib/PointFacts.olean PointFacts.lean
