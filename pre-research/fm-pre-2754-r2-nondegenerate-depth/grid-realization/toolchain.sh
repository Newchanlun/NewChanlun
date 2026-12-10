# 由 rebuild.sh 和 consume.sh 共用；不沿用可能含第一版产物的 LEAN_PATH。
: "${BOUNDED_OLEAN_DIR:?请指定原有有界流输出目录}" "${UNIVERSAL_OLEAN_DIR:?请指定原有通用流输出目录}" "${FIXED_OLEAN_DIR:?请指定原有固定层流输出目录}" "${MATHLIB_SEARCH_PATH:?请指定同版 Mathlib 的绝对路径列表}" "${LEAN_BIN:?请指定 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请指定第二版的独立输出目录}"
case "$BUILD_DIR" in /*) ;; *) echo 'BUILD_DIR 须为绝对路径。' >&2; exit 2;; esac
test -f "$BOUNDED_OLEAN_DIR/Bounded.olean" && test -f "$UNIVERSAL_OLEAN_DIR/Universal.olean" && test -f "$FIXED_OLEAN_DIR/CanonRow.olean" && test -f "$FIXED_OLEAN_DIR/Realize.olean" || { echo '底座不齐：须同时提供有界流、通用流、规范塔 CanonRow 与原 Realize。' >&2; exit 2; }
export LEAN_PATH="$BOUNDED_OLEAN_DIR:$UNIVERSAL_OLEAN_DIR:$FIXED_OLEAN_DIR:$BUILD_DIR:$MATHLIB_SEARCH_PATH"
