#!/bin/bash
set -euo pipefail
old=dbb91e0dbb40e51c31210d7258e54891cb4b56ec
one=e956ca00062f2fe2e4c91ec65f814017b205a08e
fix=b28c21a6be44254c809305b7636d9b34c9ac15fe
base=285b25acc9be0e057989f286ebf264c93dfa3ba5
head=396e3232616b7fea5cf39b066b63e27ef42913ef
main=10cd29857b1805699638177e05324c6cf152c2e5
for rev in "$old" "$one" "$fix" "$base" "$head" "$main"; do git log -1 --format='%H %P %s' "$rev"; done
for pair in "$old $fix" "$old $base" "$base $head" "$fix $head" "$one $fix" "$old $one"; do
 git merge-base --is-ancestor $pair
 echo "ancestor $pair"
done
git merge-base "$base" "$head"
git rev-parse "$base:formal_math/verification/runner/run.py"
git diff --name-only "$old" "$base"
git diff --name-only "$base" "$main"
git diff --name-only "$base" "$head"
raw(){ git diff --raw -z --no-renames --no-abbrev "$1" "$2"; }
raw "$old" "$fix" > ../before.raw
raw "$base" "$head" > ../after.raw
cmp ../before.raw ../after.raw
wc -c ../before.raw ../after.raw
git diff --numstat "$old" "$one"
git diff --numstat "$one" "$fix"
git diff --numstat "$base" "$head"
git diff "$base" "$head" | git patch-id --stable
