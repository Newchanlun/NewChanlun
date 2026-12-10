#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
. "$src/toolchain.sh"
# mkdir 要求全新输出；旧包的平名 Realize.olean 永远不进入输出。
mkdir "$BUILD_DIR"
mkdir "$BUILD_DIR/GridConstruct"
cd "$BUILD_DIR"
"$LEAN_BIN" --version
for module in Ranks GridConstruct/Realize; do
  echo "+ $module"
  "$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$src" -o "$BUILD_DIR/$module.olean" "$src/$module.lean"
done
bash "$src/consume.sh" "$src/examples/ConsumeGrid.lean"
