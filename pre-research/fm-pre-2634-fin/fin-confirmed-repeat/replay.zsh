#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
mkdir -p build logs
if [[ ${1:-} = --with-seam ]]; then
  mkdir -p build/ClockSeam
  for m in Price Market Quotes Reads Raw; do
    echo "冻结依赖 ClockSeam/$m"
    ./lean.zsh -o "build/ClockSeam/$m.olean" "ClockSeam/$m.lean"
  done
elif [[ $# -gt 0 ]]; then
  print -u2 '使用：./replay.zsh [--with-seam]'; exit 2
fi
./lean.zsh --version
for m in ClockFrame MarketRows Information RepeatFlip Outcomes; do
  echo "编译 $m"; ./lean.zsh -o "build/$m.olean" "$m.lean"
done
./lean.zsh Consumer.lean
python3 read_prices.py | tee logs/prices.txt
