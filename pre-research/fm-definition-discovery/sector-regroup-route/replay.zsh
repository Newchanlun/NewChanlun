#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
mkdir -p build evidence
./run.zsh --version > evidence/version.txt
grep -F 'version 4.36.0,' evidence/version.txt >/dev/null
for m in Weighted Tree Criterion Stability Binary Cases; do
  ./run.zsh -o build/$m.olean $m.lean > evidence/$m.log 2>&1 || { cat evidence/$m.log; exit 1; }
done
./run.zsh Audit.lean > evidence/axioms.log
for f in cases/*.json; do python3 -B read.py "$f" > "evidence/${f:t:r}.txt"; done
cat evidence/swing.txt
