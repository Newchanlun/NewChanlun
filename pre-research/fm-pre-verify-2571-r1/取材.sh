#!/bin/bash
set -eu
cd "$(dirname "$0")"
H=ba4eb31cf324640f69203aeb2aaec7a25c53b31f
B=ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb
git init -q checkout
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C checkout sparse-checkout init --cone
git -C checkout sparse-checkout set formal_math
git -C checkout fetch --depth=8 --filter=blob:none --no-tags origin "$H"
git -C checkout checkout -q --detach "$H"
git -C checkout archive "$B" formal_math > /dev/null
git -C checkout diff "$B" "$H" | git patch-id --stable
git -C checkout diff --numstat "$B" "$H"
