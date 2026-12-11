#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
mkdir -p build logs
./lean.zsh --version
if [[ ${1:-} = --with-base ]]; then
  mkdir -p build/ClockSeam
  for m in Price Market Quotes Reads Raw; do
    ./lean.zsh -o "build/ClockSeam/$m.olean" "ClockSeam/$m.lean"
  done
  ./lean.zsh -o build/ClockFrame.olean ClockFrame.lean
elif [[ $# -ne 0 ]]; then
  print -u2 '用法：./replay.zsh [--with-base]'; exit 2
fi
for m in Terminal Scope FrozenResult Example; do
  echo "编译 $m"; ./lean.zsh -o "build/$m.olean" "$m.lean"
done
./lean.zsh Consumer.lean
./lean.zsh Inspect.lean | tee logs/examples
