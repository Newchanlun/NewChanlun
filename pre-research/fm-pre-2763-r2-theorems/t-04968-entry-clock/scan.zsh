#!/bin/zsh
set -eu
cd "${0:A:h}"
mkdir -p logs
./use.zsh --run Readout.lean 1196 1511 > logs/1196.raw & p1=$!
./use.zsh --run Readout.lean 1512 1827 > logs/1512.raw & p2=$!
./use.zsh --run Readout.lean 1828 2144 > logs/1828.raw & p3=$!
./use.zsh --run Readout.lean 2145 2461 > logs/2145.raw & p4=$!
wait $p1; wait $p2; wait $p3; wait $p4
