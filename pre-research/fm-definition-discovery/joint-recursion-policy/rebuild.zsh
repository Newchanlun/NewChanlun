#!/bin/zsh
# 异机从包内项目源码建立时钟依赖，不复制第三方 olean。
set -eu
D=${0:A:h}
: ${OUT:?指定尚不存在的个人构建目录}
: ${PKGS:?指定已编译的匹配 Lake 第三方包目录}
: ${LEAN_BIN:=lean}
[[ ! -e $OUT ]] || { echo 'OUT 已存在，请换用空的新位置'; exit 2; }
mkdir "$OUT"; OUT=${OUT:A}
mkdir "$OUT/frozen"
tar -xzf "$D/frozen/bounded-live-pair-proof.tar.gz" -C "$OUT/frozen"
OUT="$OUT/clock" LEAN_BIN="$LEAN_BIN" PKGS="$PKGS" sh "$OUT/frozen/check.sh"
CLOCK_LIB="$OUT/clock" BUILD_DIR="$OUT/joint" LEAN_BIN="$LEAN_BIN" PKGS="$PKGS" zsh "$D/replay.zsh"
