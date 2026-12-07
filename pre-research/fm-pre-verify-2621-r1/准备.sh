#!/bin/bash
set -eu
r="$HOME/OrbStack/ubuntu/var/tmp/verify-2621-r1"
git init -q "$r"
cd "$r"
git remote add origin https://github.com/Newchanlun/NewChanlun.git
git fetch --quiet --depth=4 --filter=blob:none origin refs/pull/2621/head
git sparse-checkout init --cone
git sparse-checkout set formal_math
git checkout -q --detach FETCH_HEAD
