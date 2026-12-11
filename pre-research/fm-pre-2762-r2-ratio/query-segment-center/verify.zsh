#!/bin/zsh
source "${0:A:h}/runtime.zsh"
go() { "$LEAN_BIN" -j1 -DwarningAsError=true "$@"; }
go Audit.lean > evidence/axioms.log
go Coordinate.lean > evidence/coordinate.log
go --run Regress.lean > evidence/regression.log
for q in 531 532 530; do
  ./run.zsh fixture $q > "fixtures/$q.txt"
  rc=0
  ./run.zsh threshold "fixtures/$q.txt" > "evidence/cli-$q.log" 2>&1 || rc=$?
  if [[ $q == 530 ]]; then [[ $rc == 2 ]]; else [[ $rc == 0 ]]; fi
done
./run.zsh fixture free > fixtures/free.txt
./run.zsh invariant fixtures/free.txt > evidence/cli-free.log
cat evidence/regression.log
