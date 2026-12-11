#!/bin/zsh
set -eu
cd "${0:A:h}"
mkdir -p lib
./use.zsh --version
for m in SepClock SepFirst SepBudget; do
  echo "编译 $m"
  ./use.zsh -o lib/$m.olean $m.lean
done
./use.zsh SepReceipt.lean
echo '内核编译完成'
