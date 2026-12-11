#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
mkdir -p logs
./use.zsh -o Layer.olean Layer.lean
./scan.zsh
python3 extract.py > logs/window-input.jsonl
./use.zsh --run WindowProbe.lean logs/window-input.jsonl > logs/open.log
./use.zsh --run Orders.lean 1855 1856 1868 1951 1952 2007 2008 2036 2461 > logs/orders.log
./use.zsh --run Trace.lean > logs/closed.log
python3 summarize.py | tee logs/result.txt
