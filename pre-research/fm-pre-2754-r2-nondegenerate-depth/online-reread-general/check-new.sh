#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${BASE:?传入冻结 rebuild.sh 的输出目录}" "${PKGS:?传入与冻结 manifest 相符的外部库}" "${NEW:?传入尚不存在的输出目录}"
lean=${LEAN_BIN:-lean}
case "$("$lean" --version)" in "Lean (version 4.36.0,"*) ;; *) echo '需要 Lean 4.36.0' >&2; exit 2;; esac
base=$(cd "$BASE" && pwd)
ext=$(python3 - "$base/frozen/lake-manifest.json" "$PKGS" <<'PY'
import json,os,sys
from pathlib import Path
dirs=[(Path(sys.argv[2])/p['name']/'.lake/build/lib/lean').resolve() for p in json.load(open(sys.argv[1]))['packages']]
for d in dirs:
    if not d.is_dir(): raise SystemExit(f"缺外部包目录：{d}")
print(os.pathsep.join(map(str,dirs)))
PY
)
mkdir "$NEW"; cd "$NEW"
export LEAN_PATH="$PWD:$base/new:$base/base:$ext"
"$lean" --version
for m in GRGeometry GRFlow GRFinite GRConsume GRBoundary GRDecision GRControls; do
  cp "$src/$m.lean" .
  "$lean" -j1 -M6000 -DautoImplicit=false -DwarningAsError=true -R "$PWD" -o "$m.olean" "$m.lean"
  echo "通过 $m"
done
