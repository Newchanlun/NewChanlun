#!/bin/zsh
: ${REPO:=$PWD}
export REPO=${REPO:A}
source "${0:A:h}/runtime.zsh"
mkdir -p verified/{src,native,local} evidence fixtures
python3 -B native.py > evidence/native.log
go() { "$LEAN_BIN" -j1 -DwarningAsError=true "$@"; }
for m in Decision Normalize Fractals NativeChain Edges PenCertificate Handoff Windows Cases Selected; do
  go -R "$D/upstream" -o "verified/local/$m.olean" "upstream/$m.lean" > "evidence/base-$m.log"
done
for m in Rank Edit Local Observe Guards Fork Consumer Threshold Markets Boundary Book Cross Locate Worklog CutCheck Witness Examples HighControl LocalFacts; do
  go -o "verified/local/$m.olean" "$m.lean" > "evidence/$m.log"
done
./verify.zsh
