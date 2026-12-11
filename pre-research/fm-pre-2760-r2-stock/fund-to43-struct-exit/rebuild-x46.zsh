#!/bin/zsh
# 可选：已有本机冻结 X46 缓存时不运行。本目录 lib 放独立编译的 X46。
set -eu
cd "${0:A:h}"
src=$PWD/upstream/x46-src
mkdir -p "$src" lib/X46
tar -xzf upstream/x46-signal-exit-proof.tar.gz -C "$src" X46/Reader.lean X46/Prices.lean X46/Stream.lean
for mod in Reader Prices Stream; do
  ./use.zsh -R "$src" -o "lib/X46/$mod.olean" "$src/X46/$mod.lean"
done
