#!/bin/bash
set -euxo pipefail
cd checkout
H=643d65307da642edea17d4fb29d635f9876b98fa
B=516dffdba7730b720781d47d93cebe271424a9f7
V=fb3120ff13bf4cef49e8eca9ff371fcecb9d5c19
O=e83bb2d4b2a9ea36cf0fecad9e558d964f0f6123
git rev-parse origin/main HEAD
git merge-base --is-ancestor "$O" "$B"
git rev-list --parents -n 1 "$H"
test "$(git rev-list --parents -n 1 "$H")" = "$H $V $B"
git merge-base "$B" "$H"
git diff --raw -z --no-renames --no-abbrev "$B" "$H" >../new.raw
git diff --raw -z --no-renames --no-abbrev "$O" "$V" >../old.raw
cmp ../new.raw ../old.raw
wc -c ../new.raw
git diff "$B" "$H" | git patch-id --stable
git diff 9e658f8ed2a578e534bd7bb80ae3526a41069411 d6470042e88f28a383bda67949bc1ccf9c01e28d | git patch-id --stable
test "$(git merge-tree --write-tree "$V" "$B")" = "$(git rev-parse "$H^{tree}")"
git rev-parse "$V:formal_math" "$H:formal_math"
git diff --shortstat "$B" "$H"
git log --oneline "$O..$B"
git diff --name-status "$O" "$B" | tee ../logs/main-paths.txt
git diff --name-only "$B" "$H" | tee ../logs/pr-paths.txt
while IFS= read -r p; do cmp <(git show "$V:$p") <(git show "$H:$p"); done <../logs/pr-paths.txt
git diff --exit-code "$V" "$H" -- formal_math ':(exclude)formal_math/sources/cases/fm60a'
git diff --exit-code "$B" "$H" -- formal_math/statement-lock.json
