#!/bin/zsh
set -eu
cd ${0:A:h}
mkdir -p build tmp logs
./lean.zsh --version
case ${1:---cached} in
  --cached) ;;
  --from-source)
    export FROZEN_PATH=""
    mkdir -p build/ClockSeam
    for m in ClockSeam/Price ClockSeam/Quotes ClockSeam/Reads ClockFrame Terminal Scope FrozenResult Reader Raw Poly Geometry Ledger Window; do
      LEAN_SRC_ROOT=frozen ./lean.zsh -o "build/$m.olean" "frozen/$m.lean"
    done ;;
  *) print -u2 '用法：./replay.zsh [--cached | --from-source]'; exit 2 ;;
esac
for m in TechGeometry TechPairs TechRaw TechFrame TechCases; do
  ./lean.zsh -o "build/$m.olean" "$m.lean"
done
./lean.zsh ConsumerTech.lean > logs/consumer
./lean.zsh ReadTech.lean > logs/readout
diff -u evidence/readout.txt logs/readout
print '通过：原 K 几何、实账无窗、消费端及两张原生读数。'
