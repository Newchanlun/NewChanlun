#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
mkdir -p build logs
./lean.zsh --version
if [[ ${1:-} = --with-base ]]; then
  mkdir -p build/ClockSeam
  for n in Price Market Quotes Reads Raw; do
    ./lean.zsh -o "build/ClockSeam/$n.olean" "ClockSeam/$n.lean"
  done
  ./lean.zsh -o build/ClockFrame.olean ClockFrame.lean
elif [[ $# -gt 0 ]]; then
  print -u2 '用法：./replay.zsh [--with-base]'; exit 2
fi
for n in Market Pricing RealFair SessionRead BaseRead Result Family Evidence Frozen BeforeExpiry; do
  echo "编译 $n"; ./lean.zsh -o "build/$n.olean" "$n.lean"
done
./lean.zsh Consumer.lean
./lean.zsh Readout.lean | tee logs/readout
python3 reprice.py | tee logs/reprice
