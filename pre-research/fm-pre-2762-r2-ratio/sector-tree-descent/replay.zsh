#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
out=${OUT:-evidence}
mkdir -p build "$out"
v=$(./run.zsh --version)
[[ "$v" == *'version 4.36.0,'* ]] || { print -u2 -- "$v"; exit 2; }
print -- "$v" > "$out/version.txt"
for m in Gate Descent Walk Native Worlds Identifiability WordFacts GuardFacts TwinGate OneStock; do
  ./run.zsh -o "build/$m.olean" "$m.lean" > "$out/$m.log" 2>&1
done
grep -Fx true "$out/TwinGate.log" >/dev/null
./run.zsh --run Export.lean > "$out/guards.tsv"
./run.zsh --run GuardFacts.lean > "$out/guard-bind.log"
./run.zsh Audit.lean > "$out/axioms.log"
./run.zsh --run Ledger.lean demo "$out" > "$out/ledgers.tsv"
python3 -B check.py "$out" > "$out/check.tsv"
./run.zsh --run Ledger.lean path "$out/mixed.tsv" > "$out/file-path.tsv"
./run.zsh --run Ledger.lean book "$out/swap.tsv" > "$out/file-book-swap.tsv"
./run.zsh --run Ledger.lean book "$out/named-swap.tsv" > "$out/named-swap-book.tsv"
grep -Fx $'路径	输入	[0, 0]	甲' "$out/named-swap-book.tsv" >/dev/null
if ./run.zsh --run Ledger.lean path "$out/rejected.tsv" > "$out/rejected.log" 2>&1; then
  print -u2 '错误：越域个股被接纳'; exit 1
fi
grep -F '叶 甲 不满足共同笔词及背景' "$out/rejected.log" >/dev/null
cat "$out/check.tsv" "$out/file-path.tsv"
