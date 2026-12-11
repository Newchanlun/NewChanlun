#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
out=${OUT:-evidence}
: ${QSC:="/Volumes/AgentStorage/fm-2753-r2/query-segment-center"}
: ${TREE:="/Volumes/AgentStorage/fm-2753-r2/sector-tree-descent"}
[[ -r "$QSC/verified/local/Book.olean" ]] || { print -u2 '缺匹配的 QSC 编译物；见 README。'; exit 2; }
mkdir -p build "$out"
ver=$(./run.zsh --version)
[[ "$ver" == *'version 4.36.0,'* ]] || { print -u2 -- "$ver"; exit 2; }
print -- "$ver" > "$out/version.txt"
if [[ ! -r "$TREE/build/Descent.olean" ]]; then
  for m in Gate Descent; do ./run.zsh -R frozen/tree -o "build/$m.olean" "frozen/tree/$m.lean"; done
fi
for m in Criterion Binary Input Market Equiv Box Fast Original Bind Region IntTest Link Cone Lift Shapes CellsFacts Profiles Anatomy Receipt ReplayWord Counter Admission AllVotes Phase ExampleTree Family Counts Findings Routes Chart; do
  ./run.zsh -M 3500 -o "build/$m.olean" "$m.lean" > "$out/$m.log" 2>&1
done
./run.zsh Audit.lean > "$out/axioms.log"
./run.zsh --run EmitWord.lean > "$out/word.tsv"
./run.zsh --run Ledger.lean demo "$out" > "$out/ledgers.tsv"
./run.zsh --run Ledger.lean book "$out/box.tsv" 1/2 1/2 > "$out/file-box.tsv"
python3 -B check.py "$out" > "$out/check.tsv"
if ./run.zsh --run Ledger.lean book "$out/rejected.tsv" 1/2 1/2 > "$out/rejected.log" 2>&1; then
  print -u2 '拒签输入竟被接受'; exit 1
fi
grep -F '未通过共同原生笔回执、背景或正价门' "$out/rejected.log" >/dev/null
cat "$out/check.tsv"
