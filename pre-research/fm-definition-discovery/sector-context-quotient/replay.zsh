#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
out=${OUT:-evidence}
: ${MULTI:="/Volumes/AgentStorage/fm-2753-r2/sector-multicut-descent"}
[[ -r "$MULTI/build/Chart.olean" ]] || { print -u2 '缺少匹配双切域编译物；见 README 的复算依赖。'; exit 2; }
mkdir -p build "$out"
ver=$(./run.zsh --version)
[[ "$ver" == *'version 4.36.0,'* ]] || { print -u2 -- "$ver"; exit 2; }
print -- "$ver" > "$out/version.txt"
for m in Margins Contexts Probe Quotient Witness; do
  ./run.zsh -o "build/$m.olean" "$m.lean" > "$out/$m.log" 2>&1 || { cat "$out/$m.log"; exit 1; }
done
./run.zsh Audit.lean > "$out/axioms.log"
./run.zsh --run Read.lean demo "$out"
for v in scale second alias; do
  ./run.zsh --run Read.lean compare "$out/$v.tsv" "$out/$v-witness.tsv" > "$out/$v-book.tsv"
done
python3 -B check.py "$out" > "$out/check.tsv"
if ./run.zsh --run Read.lean compare "$out/outside.tsv" "$out/outside-witness.tsv" > "$out/rejected.log" 2>&1; then
  print -u2 '域外行情被误认'; exit 1
fi
grep -F 'A 未过整带双切域，不判语境等价' "$out/rejected.log" >/dev/null
cat "$out/check.tsv"
