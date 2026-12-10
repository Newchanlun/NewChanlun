#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${FORMAL_MATH_LAKE:?请指定同版工程的 formal_math/.lake}" "${BUILD_DIR:?请指定尚不存在的绝对输出目录}"
lean=${LEAN_BIN:-lean}
root="$FORMAL_MATH_LAKE/build/lib/lean"
test -f "$root/Chan/Audit/Separation/Fm82ThirdPoints.olean" && test -f "$root/Chan/Proofs/RealEndpoints.olean" || { echo '请准备对应版本的工程模块。' >&2; exit 2; }
deps="$root"; for dep in "$FORMAL_MATH_LAKE"/packages/*/.lake/build/lib/lean; do if [ -d "$dep" ]; then deps="$deps:$dep"; fi; done
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"; mkdir TowerExit
export LEAN_PATH="$deps:$BUILD_DIR"
"$lean" --version
for m in Alignment Block Case Gate; do
 "$lean" -j1 -DwarningAsError=true -DautoImplicit=false -R "$src" -o "$BUILD_DIR/TowerExit/$m.olean" "$src/TowerExit/$m.lean"
done
mkdir external; cp "$src/Consumer.lean" external/; cd external
"$lean" -j1 -DwarningAsError=true -DautoImplicit=false Consumer.lean
echo '独立 Consumer.lean 导入及应用成功'
