#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
one() {
  ./run.zsh --run Main.lean "$1" "cases/$2.json" > "evidence/$2-$1.json"
}
for c in rotation-A rotation-B greedy two-cuts single; do one select "$c"; done
for c in rotation-A two-cuts below single; do one guarantee "$c"; done
for c in one-cut weighted; do one certify "$c"; done
if ./run.zsh --run Main.lean certify cases/below.json > evidence/below-rejected.log 2>&1; then
  print -u2 '低于根的同倍率组竟获准'; exit 1
fi
grep -q '不低于根' evidence/below-rejected.log
python3 -B check.py > evidence/readings.tsv
cat evidence/readings.tsv
