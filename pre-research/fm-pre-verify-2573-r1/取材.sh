#!/bin/bash
set -eu
cd "$(dirname "$0")"
test ! -e checkout
git init -q checkout
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C checkout sparse-checkout init --cone
git -C checkout sparse-checkout set formal_math docs/chanlun/text/blog docs/agents .github scripts
git -C checkout fetch --depth=32 --filter=blob:none --no-tags origin f192d08f45fc00d69d4cbb04eac1d1c298883cb1
git -C checkout checkout -q --detach f192d08f45fc00d69d4cbb04eac1d1c298883cb1
