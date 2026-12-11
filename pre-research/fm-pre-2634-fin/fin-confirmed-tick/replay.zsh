#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
mkdir -p build logs tmp
export TMPDIR="$PWD/tmp"
mods=(Reader Raw Poly Geometry Ledger Window Accounts Witness)
case ${1:---cached} in
  --cached) ;; # 两份冻结研究件和正式库使用匹配缓存。
  --from-source)
    export FIN_OVERLAYS=""
    mkdir -p build/ClockSeam
    mods=(ClockSeam/Price ClockSeam/Quotes ClockSeam/Reads ClockFrame Terminal Scope FrozenResult
          Market Pricing RealFair SessionRead BaseRead Result $mods)
    ;;
  *) print -u2 '用法：./replay.zsh [--cached | --from-source]'; exit 2 ;;
esac
./lean.zsh --version
for m in $mods; do
  print -r -- "$m"
  ./lean.zsh -o "build/$m.olean" "$m.lean"
done
./lean.zsh Consumer.lean > logs/consumer
./lean.zsh Readout.lean > logs/readout
./lean.zsh Prices.lean > tmp/lean-prices.csv
python3 -B prices.py > tmp/independent-prices.csv
diff -u prices.csv tmp/lean-prices.csv
diff -u prices.csv tmp/independent-prices.csv
print '通过：证明、双向实账、同盘四种读法与逐行定价。'
