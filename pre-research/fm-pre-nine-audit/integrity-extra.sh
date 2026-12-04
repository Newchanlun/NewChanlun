#!/bin/bash
set -e
cd "$(dirname "$0")"; A=$PWD; D=$(dirname "$A")
for m in Nine NineK6; do
 cmp "$D/fm-pre-nine/NEW4/ChanExplore/$m.lean" "$D/fm-pre-regroup/NEW4/ChanExplore/$m.lean"
done
(cd "$A/build/regroup/NEW4" && lake env lean "$A/nine-public.lean") > inherited-axioms.log
cmp nine-axioms.log inherited-axioms.log
for t in nine regroup; do
 echo "--$t--"
 (cd "$D/fm-pre-$t" && rg --no-heading --color never -n --hidden -g '!.lake' -g '!.git' -g '*.{md,lean,cpp,h,sh,toml,txt,log,json,sha256}' '\b(sorry(Ax)?|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque)\b|decide\s*\+kernel' . || true)
done
