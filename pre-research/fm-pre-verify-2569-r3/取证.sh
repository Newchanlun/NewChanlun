#!/bin/bash
set -eu
cd "$(dirname "$0")/checkout"
a=ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb
b=f9ea058a94363ceacc5c9c07c206693d59ba0823
v=8fb88cddd721970df563cc3c200414d2ebe35174
h=779188dc97fc8d7eea600641b3f48b853c660622
set -x
git ls-remote origin refs/heads/main refs/pull/2569/head
git merge-base --is-ancestor "$a" "$b"
git rev-list --parents -n 1 "$h"
git diff --raw -z --no-renames --no-abbrev "$a" "$v" > ../old.raw
git diff --raw -z --no-renames --no-abbrev "$b" "$h" > ../new.raw
cmp ../old.raw ../new.raw
wc -c ../old.raw ../new.raw
git diff "$b" "$h" | git patch-id --stable
git merge-tree --write-tree "$v" "$b"
git rev-parse "$h^{tree}"
git diff --name-status "$a" "$b"
git diff --name-status "$b" "$h"
git diff --numstat "$b" "$h" -- formal_math/statement-lock.json
gh pr view 2568 -R Newchanlun/NewChanlun --json mergeCommit,state
