#!/bin/bash
set -euo pipefail
B=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d
M=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1
git diff --name-only "$B" HEAD > ../files
git diff "$B" HEAD | git patch-id --stable > "$M/patch.log"
git rev-parse "$B:formal_math/verification/runner/run.py" > "$M/runner.log"
git diff --name-status "$B" HEAD > "$M/paths.log"
while read -r p; do
 printf '\n%s\n' "$p"
 nl -ba "$p"
done < ../files > "$M/source.log"
sed -n 's|^formal_math/||;s|\.lean$||;s|/|.|g;p' ../files > ../modules

