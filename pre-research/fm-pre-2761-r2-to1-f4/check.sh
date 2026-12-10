#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
if [ "$#" -eq 1 ]; then
  repo=$(cd "$1" && pwd -P)
  math="$repo/formal_math/.lake"; lab="$repo/formal_lab/.lake"
elif [ "$#" -eq 0 ] && [ -n "${F4_CACHE:-}" ]; then
  math="$F4_CACHE/mathLake"; lab="$F4_CACHE/labLake"
else
  echo '用法：bash check.sh /path/to/NewChanlun，或指定 F4_CACHE；见 结论.md。' >&2
  exit 2
fi
for mod in ChanLab/Proved/Option/RatioStructIso ChanLab/Proved/Signal/OptionCounterexampleCases; do
  [ -f "$lab/build/lib/lean/$mod.olean" ] || { echo "缺少 $mod 的编译产物；请先按结论.md准备固定基线。" >&2; exit 2; }
done
if [ -n "${LEAN_BIN:-}" ]; then
  lean=("$LEAN_BIN")
elif command -v elan >/dev/null; then
  lean=(elan run leanprover/lean4:v4.36.0 lean)
elif [ -x "${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]; then
  lean=("${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.36.0/bin/lean")
else
  echo '找不到 Lean 4.36.0：安装 Elan 或用 LEAN_BIN 指定编译器。' >&2; exit 2
fi
version=$("${lean[@]}" --version)
case "$version" in "Lean (version 4.36.0,"*) ;; *) echo "工具链不匹配：$version" >&2; exit 2;; esac
out=$(mktemp -d "${TMPDIR:-/tmp}/fin-to1-f4.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
deps="$out:$lab/build/lib/lean:$math/build/lib/lean"
for d in "$math"/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then deps="$deps:$d"; fi; done
export LEAN_PATH="$deps"
printf '%s\n' "$version"
for mod in Basic Geometry Signals F4; do
  "${lean[@]}" -j1 -DautoImplicit=false -DwarningAsError=true -R "$src" -o "$out/$mod.olean" "$src/$mod.lean"
  printf '通过 %s.lean\n' "$mod"
done
