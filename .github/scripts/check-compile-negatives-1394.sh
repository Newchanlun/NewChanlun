#!/usr/bin/env bash
# #1608：执行 #1394 的两个编译负例，断言它们仍然「编译失败，且失败在负例块本身」。
# 负例只在 `--cfg` 打开时编译，普通构建和 cargo test 都不会碰到；没有本入口时，负例是否仍被拒绝无人检查。
# 判据：rustc 退出码为 1（正常编译错误，非 0 且非崩溃/信号终止）；至少一条 error；每条 error 的编号都在该负例允许的集合内（默认 E0308），且落在负例块（cfg 行起 20 行内）。
# #1890：只读快照负例另允许 E0599（无此方法）、E0616（私有字段）；白名单负例只允许 E0451（私有字段构造），
#   并要求错误条数恰好等于负例行数（第 5 参数），防止一行被拒就掩盖其余几行意外编译通过。
# 任一不满足即失败：负例意外编译通过，或因别处的无关错误失败，都不能当作「边界仍然拒绝」。
# 用法：在 rust/ 目录下运行。
set -uo pipefail

# 四条负例共享同一 s_structure_session 依赖图：用 --profile test 复用前步 cargo test 已编好的
# libnewchan_rust，并在 RUSTC_WRAPPER 拦截最终 bin 的 rustc 命令行后并发执行 4 路 --emit=metadata
# 类型检查（各用独立 --out-dir，零污染 target/），校验与输出顺序与串行版逐字一致。
WORK_DIR=$(mktemp -d "${TMPDIR:-/tmp}/compile-negatives-1394.XXXXXX") || {
  echo "FAIL check-compile-negatives-1394: mktemp -d 创建临时目录失败" >&2
  exit 1
}
if [ -z "$WORK_DIR" ] || [ ! -d "$WORK_DIR" ]; then
  echo "FAIL check-compile-negatives-1394: 临时目录无效" >&2
  exit 1
fi
trap 'rm -rf "$WORK_DIR"' EXIT

CFGS=(
  "issue1394_capture_callback_refusal"
  "issue1394_closed_owner_refusal"
  "issue1890_read_snapshot_refusal"
  "issue1890_snapshot_query_refusal"
)
FILES=(
  "src/bin/s_session_v2/content_store.rs"
  "src/bin/s_session_v3/audit_store.rs"
  "src/bin/s_session_v3/history.rs"
  "src/bin/s_session_v3/history.rs"
)
TEST_FLAGS=(
  "--test"
  ""
  ""
  ""
)
CODES=(
  "E0308"
  "E0308"
  "E0308|E0599|E0616"
  "E0451"
)
EXPECTED=(
  ""
  ""
  "9"
  "1"
)

STARTS=()
: > "$WORK_DIR/jobs.tsv"
for i in "${!CFGS[@]}"; do
  start=$(grep -n "${CFGS[$i]})" "${FILES[$i]}" | grep -m1 '#\[cfg' | cut -d: -f1)
  if [ -z "$start" ]; then
    echo "FAIL ${CFGS[$i]}: ${FILES[$i]} 中找不到 #[cfg(...${CFGS[$i]}...)]"
    exit 1
  fi
  STARTS+=("$start")
  printf '%s\t%s\t%s\n' "$i" "${CFGS[$i]}" "${TEST_FLAGS[$i]}" >> "$WORK_DIR/jobs.tsv"
done

WRAPPER="$WORK_DIR/rustc_wrapper.sh"
cat > "$WRAPPER" <<'WRAPPER_EOF'
#!/usr/bin/env bash
set -uo pipefail

is_target=0
prev=""
for arg in "$@"; do
  if [ "$prev" = "--crate-name" ] && [ "$arg" = "s_structure_session" ]; then
    is_target=1
    break
  fi
  prev="$arg"
done

if [ "$is_target" -eq 0 ]; then
  if [ -n "${CN1394_ORIG_WRAPPER:-}" ]; then
    exec "$CN1394_ORIG_WRAPPER" "$@"
  fi
  exec "$@"
fi

RUSTC_BIN="$1"
shift

BASE_ARGS=()
skip_next=0
while [ "$#" -gt 0 ]; do
  arg="$1"
  shift
  if [ "$skip_next" -eq 1 ]; then
    skip_next=0
    continue
  fi
  case "$arg" in
    --test)
      continue
      ;;
    --error-format=*|--error-format|--json=*|--json)
      if [ "$arg" = "--error-format" ] || [ "$arg" = "--json" ]; then skip_next=1; fi
      continue
      ;;
    --emit=*|--emit)
      if [ "$arg" = "--emit" ]; then skip_next=1; fi
      continue
      ;;
    --out-dir|-o)
      skip_next=1
      continue
      ;;
    --out-dir=*)
      continue
      ;;
    --cfg)
      if [ "$#" -gt 0 ] && [ "$1" = "hc_compile_negatives_1394_probe" ]; then
        skip_next=1
        continue
      fi
      ;;
  esac
  BASE_ARGS+=("$arg")
done

run_one() {
  local idx="$1" cfg="$2" test_flag="$3"
  local out_dir="$CN1394_WORK_DIR/rmeta_${idx}"
  mkdir -p "$out_dir"
  local extra=(--emit=metadata --out-dir "$out_dir")
  if [ -n "$test_flag" ]; then
    extra+=("$test_flag")
  fi
  extra+=(--cfg "$cfg")
  "$RUSTC_BIN" "${BASE_ARGS[@]}" "${extra[@]}" > "$CN1394_WORK_DIR/out_${idx}" 2>&1
  printf '%s\n' "$?" > "$CN1394_WORK_DIR/rc_${idx}"
}

pids=()
while IFS=$'\t' read -r idx cfg test_flag; do
  run_one "$idx" "$cfg" "$test_flag" &
  pids+=("$!")
done < "$CN1394_WORK_DIR/jobs.tsv"
failed=0
for pid in "${pids[@]}"; do
  wait "$pid" || failed=1
done
if [ "$failed" -eq 0 ]; then
  touch "$CN1394_WORK_DIR/captured_ok"
fi
exit 99
WRAPPER_EOF
chmod +x "$WRAPPER"

CN1394_FEATURES="${CN1394_FEATURES:-s_session}"
cargo_out=$(
  CN1394_WORK_DIR="$WORK_DIR" \
  CN1394_ORIG_WRAPPER="${RUSTC_WRAPPER:-}" \
  RUSTC_WRAPPER="$WRAPPER" \
  cargo rustc --profile test --locked --no-default-features --features "$CN1394_FEATURES" --bin s_structure_session -- --cfg hc_compile_negatives_1394_probe 2>&1
)
cargo_rc=$?

if [ ! -f "$WORK_DIR/captured_ok" ]; then
  printf '%s\n' "$cargo_out" | tail -60
  echo "FAIL check-compile-negatives-1394: 依赖或入口编译未到达 s_structure_session（rc=${cargo_rc}）"
  exit 1
fi

validate() {
  local idx="$1" cfg="$2" file="$3" start="$4" codes="${5:-E0308}" expected="${6:-}"
  local out rc
  if [ ! -f "$WORK_DIR/out_${idx}" ] || [ ! -f "$WORK_DIR/rc_${idx}" ]; then
    echo "FAIL ${cfg}: 缺少编译输出或退出码记录（idx=${idx}）"; return 1
  fi
  out=$(cat "$WORK_DIR/out_${idx}") || return 1
  rc=$(cat "$WORK_DIR/rc_${idx}") || return 1
  if ! [[ "$rc" =~ ^[0-9]+$ ]]; then
    echo "FAIL ${cfg}: 退出码记录无效（rc='${rc}'）"; return 1
  fi
  if [ "$rc" -eq 0 ]; then
    echo "FAIL ${cfg}: 负例编译通过，类型边界不再拒绝旧写法"; return 1
  fi
  if [ "$rc" -ne 1 ]; then
    printf '%s\n' "$out" | tail -40
    echo "FAIL ${cfg}: rustc 异常退出（rc=${rc}，预期编译错误退出码 1）"; return 1
  fi
  local errors locations
  errors=$(printf '%s\n' "$out" | grep -E '^error(\[E[0-9]+\])?: ' | grep -v '^error: could not compile' | grep -v '^error: aborting due to ' || true)
  if [ -z "$errors" ]; then
    printf '%s\n' "$out" | tail -40
    echo "FAIL ${cfg}: rustc 失败但没有编译错误（rc=${rc}）"; return 1
  fi
  if printf '%s\n' "$errors" | grep -qvE "^error\[(${codes})\]: "; then
    printf '%s\n' "$out" | tail -60
    echo "FAIL ${cfg}: 出现 ${codes} 以外的错误，不能证明是负例本身被拒"; return 1
  fi
  locations=$(printf '%s\n' "$out" | grep -A1 -E "^error\[(${codes})\]: " | grep -E '^ *--> ' | sed -E 's/^ *--> //')
  local loc path line
  while IFS= read -r loc; do
    path=${loc%%:*}; line=$(printf '%s' "$loc" | cut -d: -f2)
    if [ "$path" != "$file" ] || [ "$line" -lt "$start" ] || [ "$line" -gt $((start + 20)) ]; then
      printf '%s\n' "$out" | tail -60
      echo "FAIL ${cfg}: 错误位置 ${loc} 不在负例块 ${file}:${start}+20 内"; return 1
    fi
  done <<< "$locations"
  local count
  count=$(printf '%s\n' "$errors" | wc -l | tr -d ' ')
  if [ -n "$expected" ] && [ "$count" != "$expected" ]; then
    printf '%s\n' "$out" | tail -80
    echo "FAIL ${cfg}: 期望 ${expected} 条错误，实际 ${count} 条"; return 1
  fi
  echo "PASS ${cfg}: rc=${rc}，$(printf '%s\n' "$errors" | wc -l | tr -d ' ') 条 ${codes}，均在 ${file}:${start}+20 内"
}

status=0
for i in "${!CFGS[@]}"; do
  validate "$i" "${CFGS[$i]}" "${FILES[$i]}" "${STARTS[$i]}" "${CODES[$i]}" "${EXPECTED[$i]}" || status=1
done
exit $status
