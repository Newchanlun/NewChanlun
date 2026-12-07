#!/bin/bash
set -eu
cd "$(dirname "$0")"
test ! -e checkout
git init -q checkout
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C checkout sparse-checkout init --cone
git -C checkout sparse-checkout set formal_math docs/chanlun/text/blog docs/agents .github scripts
git -C checkout fetch --depth=32 --filter=blob:none --no-tags origin 8fb88cddd721970df563cc3c200414d2ebe35174
git -C checkout checkout -q --detach 8fb88cddd721970df563cc3c200414d2ebe35174
