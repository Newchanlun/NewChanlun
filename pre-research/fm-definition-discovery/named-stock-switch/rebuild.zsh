#!/bin/zsh
set -eu
D=${0:A:h}
: ${OUT:?指定尚不存在的个人构建目录}
: ${PKGS:?指定已编译且与冻结 manifest 匹配的 Lake 第三方包目录}
: ${LEAN_BIN:=lean}
[[ ! -e "$OUT" ]] || { echo 'OUT 已存在：请选择新目录' >&2; exit 2; }
mkdir "$OUT"; OUT=${OUT:A}; PKGS=${PKGS:A}
mkdir "$OUT/frozen"
tar -xzf "$D/frozen/joint-recursion-policy-source.tar.gz" -C "$OUT/frozen"
OUT="$OUT/base" PKGS="$PKGS" LEAN_BIN="$LEAN_BIN" zsh "$OUT/frozen/rebuild.zsh"
BASE_LIB="$OUT/base/joint" CLOCK_LIB="$OUT/base/clock" BUILD_DIR="$OUT/new" PKGS="$PKGS" LEAN_BIN="$LEAN_BIN" zsh "$D/replay.zsh"
