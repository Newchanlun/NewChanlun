#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
mkdir -p build/ClockSeam logs
./lean.zsh --version
for m in Price Market Quotes Reads Raw; do
 echo "编译 ClockSeam/$m"
 ./lean.zsh -o "build/ClockSeam/$m.olean" "ClockSeam/$m.lean"
done
./lean.zsh Consumer.lean
python3 reprice.py | tee logs/receipts.tsv
