#!/bin/bash
set -e
cd "$(dirname "$0")"
for name in Axioms AbsorbRegression AbsorbEval AbsorbBEval; do
 path="ChanTest/$name.lean"
 if [ "$name" = Axioms ]; then path="../tmp/Axioms.lean"; fi
 ./run lake env lean "$path" > "logs/$name.log" 2>&1
 echo "$name exit=0" >> logs/rerun-status
done
./run lake env lean ../../fm33-pre-parsepens/NEW4/ChanExplore/ParsePens.lean > logs/parsepens.log 2>&1
echo 'ParsePens exit=0' >> logs/rerun-status
