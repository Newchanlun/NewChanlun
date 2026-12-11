#!/bin/sh
# 在一个新目录里单独编译独审消费者与本件；只接受冻结项目库和 manifest 中的外部包。
set -eu
D=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${NEW_LIB:?须为不存在的目录}" "${FROZEN_LIB:?}" "${MATHLIB_SEARCH_PATH:?}"
: "${LEAN_BIN:=lean}"
mkdir "$NEW_LIB"
cd "$NEW_LIB"
export LEAN_PATH="$PWD:$FROZEN_LIB:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" --version
for m in Audit ADReader ADGeometry ADContract ADLocal ADFlow ADTime ADResult ADHistory ADExamples; do
  case "$m" in
    Audit) cp "$D/upstream/Audit.lean" . ;;
    *) cp "$D/source/$m.lean" . ;;
  esac
  "$LEAN_BIN" -j1 -DautoImplicit=false -DwarningAsError=true -R "$PWD" -o "$m.olean" "$m.lean"
  echo "通过 $m"
done
