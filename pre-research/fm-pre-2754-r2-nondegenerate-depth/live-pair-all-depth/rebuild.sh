#!/bin/sh
set -eu
D=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${PKGS:?设置与冻结 manifest 相符的已编译 Lake 包目录}"
: "${OUT:?设置不存在的绝对输出目录}"
: "${LEAN_BIN:=lean}"
mkdir "$OUT"
OUT=$(cd "$OUT" && pwd)
mkdir "$OUT/frozen"
tar -xzf "$D/upstream/live-pair-stream-proof.tar.gz" -C "$OUT/frozen"
MATHLIB_SEARCH_PATH=$(python3 - "$OUT/frozen/lake-manifest.json" "$PKGS" <<'PY'
import json,os,sys
from pathlib import Path
paths=[(Path(sys.argv[2])/p["name"]/".lake/build/lib/lean").resolve()
       for p in json.loads(Path(sys.argv[1]).read_text())["packages"]]
for path in paths:
    if not path.is_dir(): raise SystemExit(f"缺外部包目录：{path}")
print(os.pathsep.join(map(str,paths)))
PY
)
export MATHLIB_SEARCH_PATH LEAN_BIN
BUILD_DIR="$OUT/base" sh "$OUT/frozen/check.sh" > "$OUT/frozen.log" 2>&1
FROZEN_LIB="$OUT/base" NEW_LIB="$OUT/new" sh "$D/check-new.sh" > "$OUT/consumer.log" 2>&1
cat "$OUT/consumer.log"
