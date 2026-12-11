#!/bin/sh
set -eu
D=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${OUT:?请设为尚不存在的构建目录}" "${PKGS:?与上包 manifest 相同的已编第三方 Lake 包目录}"
: "${LEAN_BIN:=lean}"
case "$("$LEAN_BIN" --version)" in 'Lean (version 4.36.0,'*) ;; *) echo '需要 Lean 4.36.0'; exit 2;; esac
mkdir "$OUT"; OUT=$(cd "$OUT" && pwd); export LEAN_BIN PKGS
mkdir "$OUT/up"; tar -xzf "$D/upstream/all-depth-proof.tar.gz" -C "$OUT/up"
mkdir -p "$OUT/original/frozen"; tar -xzf "$OUT/up/upstream/live-pair-stream-proof.tar.gz" -C "$OUT/original/frozen"
M=$(python3 - "$OUT/original/frozen/lake-manifest.json" "$PKGS" <<'PY'
import json, sys, os
from pathlib import Path
print(os.pathsep.join(str((Path(sys.argv[2])/p["name"]/".lake/build/lib/lean").resolve()) for p in json.loads(Path(sys.argv[1]).read_text())["packages"]))
PY
)
export MATHLIB_SEARCH_PATH="$M"
BUILD_DIR="$OUT/original/base" sh "$OUT/original/frozen/check.sh" > "$OUT/original/frozen.log" 2>&1
FROZEN_LIB="$OUT/original/base" NEW_LIB="$OUT/original/new" sh "$OUT/up/check-new.sh" > "$OUT/original/consumer.log" 2>&1
AD_LIB="$OUT/original/new" BASE_LIB="$OUT/original/base" NEW_LIB="$OUT/new" sh "$D/check-new.sh"
