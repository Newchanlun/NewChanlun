#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${OUT:?设置尚不存在的绝对输出目录}" "${PKGS:?设置冻结外部库目录}"
case "$OUT" in /*) ;; *) echo 'OUT 须用绝对路径' >&2; exit 2;; esac
export PKGS=$(cd "$PKGS" && pwd)
mkdir "$OUT"; cd "$OUT"; mkdir packet
tar -xzf "$src/all-depth-proof.tar.gz" -C packet
OUT="$PWD/base-cold" sh packet/rebuild.sh > upstream.log 2>&1
BASE="$PWD/base-cold" NEW="$PWD/general" sh "$src/check-new.sh" > general.log 2>&1
cat general.log
