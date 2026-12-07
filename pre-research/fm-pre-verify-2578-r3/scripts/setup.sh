#!/bin/bash
set -euxo pipefail
h=643d65307da642edea17d4fb29d635f9876b98fa
b=516dffdba7730b720781d47d93cebe271424a9f7
git init -q checkout
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C /Users/silencehan/Projects/NewChanlun rev-parse --path-format=absolute --git-path objects >checkout/.git/objects/info/alternates
cd checkout
git ls-remote origin refs/heads/main refs/pull/2578/head
git fetch --depth=8 --filter=blob:none origin main refs/pull/2578/head
git sparse-checkout set --no-cone '/formal_math/' '/scripts/*devskim*' '/.github/devskim*.json'
git checkout -q --detach "$h"
