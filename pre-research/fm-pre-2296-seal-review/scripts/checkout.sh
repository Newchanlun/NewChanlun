#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test ! -e checkout
git clone --quiet --shared --no-checkout /Users/silencehan/Projects/NewChanlun checkout
git -C checkout sparse-checkout init --no-cone
printf '/formal_math/\n/docs/agents/doctrine-rules.md\n/docs/chanlun/text/blog/\n/.github/workflows/\n' | git -C checkout sparse-checkout set --no-cone --stdin
git -C checkout checkout --quiet --detach 4f151271be6c716cac7cea797d02f02b5a54b4cd
test "$(git -C checkout rev-parse HEAD)" = 4f151271be6c716cac7cea797d02f02b5a54b4cd
