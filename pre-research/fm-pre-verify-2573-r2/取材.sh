#!/bin/bash
set -eu
cd "$(dirname "$0")"
git init -q checkout
git -C checkout sparse-checkout init --cone
git -C checkout sparse-checkout set formal_math
git -C checkout remote add origin https://github.com/Newchanlun/NewChanlun.git
git -C checkout fetch -q --depth=16 --filter=blob:none --no-tags origin 708071162e10256d67ff8e477557bfba8732d4f2
git -C checkout checkout -q --detach FETCH_HEAD
