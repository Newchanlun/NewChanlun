#!/bin/bash
set -eu
cd "$(dirname "$0")"
test ! -e checkout
git init -q checkout
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C checkout sparse-checkout init --cone
git -C checkout sparse-checkout set formal_math docs/chanlun/text/blog docs/agents .github scripts
git -C checkout fetch --depth=32 --filter=blob:none --no-tags origin 1734b707339e363b973e74fefc54b77cd6653772
git -C checkout checkout -q --detach 1734b707339e363b973e74fefc54b77cd6653772
