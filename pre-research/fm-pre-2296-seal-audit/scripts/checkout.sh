#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test ! -e checkout
git clone --quiet --shared --no-checkout /Users/silencehan/Projects/NewChanlun checkout
git -C checkout sparse-checkout init --no-cone
printf '/formal_math/\n/.github/workflows/\n' | git -C checkout sparse-checkout set --no-cone --stdin
git -C checkout checkout --quiet --detach 2a84466a7c39fa2648c9824e885c6e912e8103cd
test "$(git -C checkout rev-parse HEAD)" = 2a84466a7c39fa2648c9824e885c6e912e8103cd
