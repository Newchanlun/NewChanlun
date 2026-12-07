#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
b=$(jq -r .base PR.json)
h=$(jq -r .head PR.json)
test "$(git -C checkout rev-parse HEAD)" = "$h"
test "$(git -C checkout merge-base "$b" "$h")" = "$b"
git -C checkout diff --numstat "$b" "$h"
git -C checkout diff "$b" "$h" | git patch-id --stable
git -C checkout diff --exit-code "$b" "$h" -- formal_math/statement-lock.json
