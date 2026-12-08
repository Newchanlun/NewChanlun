#!/usr/bin/env bash
set -eo pipefail
cd /var/tmp/fm-pre-2633-verify-2641-r2/repo
base=6077b25898ea3c35859929537bc75219837f418e
first=4775b43c6a3d959a37edfd8227a5abe0145fecbb
head=c22fc9818889658f915c516ffd6623e785571455
test "$(git rev-parse HEAD)" = "$head"
test "$(git rev-parse HEAD^)" = "$first"
git rev-parse --is-shallow-repository
git sparse-checkout list
git merge-base "$base" "$head"
id=$(git diff "$base" "$head" | git patch-id --stable)
echo "patch-id: $id"
test "${id%% *}" = 0b2a57d540646ea1a9a12a5988a9d89c42b72b20
git diff --name-only "$first" "$head"
test "$(git diff --name-only "$first" "$head")" = formal_lab/README.md
git rev-parse "$first:formal_lab/tools" "$head:formal_lab/tools"
test "$(git rev-parse "$first:formal_lab/tools")" = "$(git rev-parse "$head:formal_lab/tools")"
git diff -U0 "$first" "$head" -- formal_lab/README.md
