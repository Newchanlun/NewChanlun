#!/bin/sh
set -eu
D=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${NEW_LIB:?须为尚不存在的绝对目录}" "${AD_LIB:?}" "${BASE_LIB:?}" "${MATHLIB_SEARCH_PATH:?}" "${LEAN_BIN:=lean}"
"$LEAN_BIN" --version
mkdir "$NEW_LIB"
export LEAN_PATH="$NEW_LIB:$AD_LIB:$BASE_LIB:$MATHLIB_SEARCH_PATH"
cd "$D/source"
for m in BoundTile BoundLane BoundBooks BoundOffer BoundEvent BoundPath BoundFlow BoundCover Bound92Geom Frozen443 Bound92 BoundSnapshot BoundFamily BoundConsumer BoundProbe; do
  "$LEAN_BIN" -j1 -DautoImplicit=false -DwarningAsError=true -R "$PWD" -o "$NEW_LIB/$m.olean" "$m.lean"
  echo "通过 $m"
done
sh "$D/export-cycle.sh" > "$NEW_LIB/generated.csv"
python3 "$D/compare.py" "$NEW_LIB/generated.csv"
