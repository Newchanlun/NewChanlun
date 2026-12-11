#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
mkdir -p build evidence
./run.zsh --version > evidence/version.txt
grep -q 'version 4.36.0,' evidence/version.txt
for m in Weighted Tree Criterion Stability Binary; do
  ./run.zsh -R frozen -o "build/$m.olean" "frozen/$m.lean"
done
for m in Stop Fork Kill Choose Select RunTree Boundary Witness Read; do
  ./run.zsh -o "build/$m.olean" "$m.lean" > "evidence/$m.log" 2>&1 || { cat "evidence/$m.log"; exit 1; }
done
./run.zsh Audit.lean > evidence/axioms.log
./consume.zsh
