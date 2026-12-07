#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../checkout"
H=3a06aad51d54aea8056cec71028733f52b336a7a
B=dc21f39b075fdc0d91ebd3a45318b6e5c2104220
R=5dc844ce97fac1e413835bb1f2358823f597f49b
O=f91b3d5849d928479d208386f020ca1337db854e
git rev-parse HEAD
git show -s --format='%H %P' "$H" "$R"
git merge-base "$H" "$B"
git diff "$B" "$H" | git patch-id --stable
git diff --name-status "$B" "$H"
git diff --numstat "$O" "$R"
git diff --shortstat "$O" "$R"
git diff "$O" "$R" >../logs/返修.diff
git diff --exit-code "$R" "$H" -- formal_math/
files=()
while IFS= read -r f; do files+=(":(exclude)$f"); done < <(git diff --name-only "$B" "$H")
git diff --exit-code "$B" "$H" -- . "${files[@]}"
git diff "$B" "$H" -- formal_math/{Chan/{Defs,Hypotheses,Audit},statement-lock.json,formalization.yaml,HISTORY.md} | wc -c
