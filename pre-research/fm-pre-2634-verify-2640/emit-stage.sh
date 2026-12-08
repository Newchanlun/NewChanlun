#!/bin/bash
set -e -o pipefail
root=/var/tmp/fm-pre-2634-verify-2640
art="$root/evidence"
entry=/private/tmp/fm-pre-2634-verify-2640/run-env.sh
cd "$root/repo"
# 同一 Git 根下的临时研究包；../formal_math 及其唯一依赖副本保持不变。
test ! -e emit-lab
cp -a --reflink=auto formal_lab emit-lab
bash "$entry" emit-write . python3 -I emit-lab/tools/sm.py falsify --pred ChanLabTools.SmallModelSamples.allTriplesOverlap --import ChanLabTools.SmallModelSamples --len 3..5 --emit Probe --out "$art/emitted.json"
bash "$entry" emit-admit . python3 -I emit-lab/tools/lab.py admit --check
path=emit-lab/ChanLab/Refuted/Probe/SM_ChanLabTools_SmallModelSamples_allTriplesOverlap_L3.lean
grep -n 'import ' "$path" > "$art/emit-imports.log"
cp "$path" "$art/"
bash "$entry" emit-decide emit-lab lake env lean /private/tmp/fm-pre-2634-verify-2640/EmitCheck.lean
