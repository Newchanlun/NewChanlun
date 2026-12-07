#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
{ cat src/.git/info/sparse-checkout; printf '/scripts/fm_env.sh\n/.github/workflows/formal-math.yml\n'; jq -r '.files[].path | "/"+.' src/.github/devskim-reviewed-1488.json; } > logs/sparse-patterns.txt
git -C src sparse-checkout set --no-cone --stdin <logs/sparse-patterns.txt
