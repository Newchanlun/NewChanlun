#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-delay
cd "$root/repo/formal_math"
test "$(git rev-parse HEAD)" = 25f7bebb53895d491a4618eede89bb391db47676
export FM_TMPDIR="$root/tmp"
source ../scripts/fm_env.sh
packages="$PWD/.lake/packages"
test "$(realpath "$packages")" = "$packages"
test "$(realpath "$packages/mathlib")" = "$packages/mathlib"
test -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Data/List/Dedup.olean"
bad=$(find "$packages" -type l ! -exec sh -c '
  case "$(realpath "$1")" in "$2"/*) exit 0 ;; *) exit 1 ;; esac
' _ {} "$packages" \; -print -quit)
test -z "$bad"
lake --version

# 只编译检出中的 Chan 模块，包依赖一律从预编译产物读取。
lib="$PWD/.lake/build/lib/lean"
compile() {
  local name="$1" file out dep
  file="${name//.//}.lean"
  out="$lib/${name//.//}.olean"
  test -f "$file"
  test ! -f "$out" || return 0
  while IFS= read -r dep; do
    compile "$dep" || return 1
  done < <(awk '/^((public|meta) )*import (all )?Chan\./ {print $NF}' "$file")
  mkdir -p "${out%/*}"
  printf '编译 %s\n' "$name"
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out" "$file"
}
for name in "$@"; do
  compile "$name"
done
