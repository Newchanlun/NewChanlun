#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test ! -e checkout
git clone --quiet --shared --no-checkout /Users/silencehan/Projects/NewChanlun checkout
git -C checkout sparse-checkout init --no-cone
printf '/formal_math/\n/docs/agents/doctrine-rules.md\n/docs/chanlun/text/blog/\n/.github/workflows/\n' | git -C checkout sparse-checkout set --no-cone --stdin
git -C checkout checkout --quiet --detach dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
test "$(git -C checkout rev-parse HEAD)" = dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
