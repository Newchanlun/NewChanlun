#!/bin/bash
set -eu
cd "$(dirname "$0")/checkout"
B=7e2a35d9e7dbc5571fd6dfb12827b022a866c95a
git archive "$B" formal_math >/dev/null
git cat-file -p "$B:scripts/fm_env.sh" >/dev/null
git cat-file -p "$B:.github/workflows/formal-math.yml" >/dev/null
