#!/usr/bin/env bash
set -euo pipefail

# #1394/#1481：只执行「开某个 TestOnly 特性后才编译出来」的测试。
# 其余同名测试与不带该特性的 s_session 步同体，已在那一步执行（#1588 起为 ci.yml 的 rust-test-s-session 各分片）；
# 这里只补特性新增的那一批。
# 用法（在 rust/ 下）：test-feature-delta.sh <feature>
# 门：两份 --list 都须成功；新增集合为空即失败（只编译不执行、或一个都没编出来，都按无锁计）。

if (( $# != 1 )); then
  echo "usage: $0 <feature>" >&2
  exit 64
fi
readonly feature="$1"
readonly base_features="s_session"
# #1875：CI_DELTA_SKIP_FILE（可选）每行「<lib|bin> <测试全名>」，列出同一 CI 内另有作业以相同 features 逐名精确执行的测试
#   （同为 dev 档，但对方依赖优化级别与进程模型不同：每条单独进程、--exact），这里不再重复执行。
#   「新增集合为空即失败」与「特性移除测试」两道门仍按完整集合判定；跳过条数写进日志。
readonly skip_file="${CI_DELTA_SKIP_FILE:-}"
if [[ -n "$skip_file" && ! -r "$skip_file" ]]; then
  echo "::error title=Feature delta skip list unreadable::$skip_file" >&2
  exit 1
fi
# #1875：CI_DELTA_TARGETS（可选，默认 "lib bin"）限定本次执行的目标集合（"lib"、"bin" 或 "lib bin"），
#   允许把零耗时的 lib 新增测试放到已预热 s_session --lib 的 content 组单次编译执行，
#   native-a/b 只编并跑 bin，避免重复编译两遍 --lib。非法/空/重复值立即 fail-loud 退出 64。
readonly targets_spec="${CI_DELTA_TARGETS-lib bin}"
seen_lib=0
seen_bin=0
case "$targets_spec" in
  "lib bin") targets=(lib bin); seen_lib=1; seen_bin=1 ;;
  "bin lib") targets=(bin lib); seen_lib=1; seen_bin=1 ;;
  "lib") targets=(lib); seen_lib=1 ;;
  "bin") targets=(bin); seen_bin=1 ;;
  *)
    echo "::error title=Invalid CI_DELTA_TARGETS::CI_DELTA_TARGETS must be 'lib', 'bin', or 'lib bin' (got '$targets_spec')" >&2
    exit 64
    ;;
esac
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

list_tests() {
  local features="$1" out="$2"
  shift 2
  local cmd=(env)
  # 仅对带特性的 S bin 局部开 opt-level=1（debug_assertions/overflow_checks 保持 dev 默认 true，
  # 其余仅 --list 或零耗时 lib 步保持 -O0，第三方依赖复用 opt-level=2 缓存）。
  if [[ "$features" != "$base_features" && " $* " == *" --bin "* ]]; then
    cmd+=(CARGO_PROFILE_DEV_OPT_LEVEL=1)
  fi
  "${cmd[@]}" cargo test --locked --features "$features" "$@" --jobs "${CI_CARGO_JOBS:-1}" -- --list >"$out.raw"
  sed -n 's/: test$//p' "$out.raw" | LC_ALL=C sort >"$out"
}

# #1875：CI_TEST_PART=i/N 时只执行新增集合中按名字排序后第 i、i+N、i+2N… 个（i 从 0 起）。N 个作业各取一份，
#   并集恰为新增集合、互不重叠；每个作业的机器上仍是 RUST_TEST_THREADS 个线程，同机负载与不拆时相同。
#   「新增集合为空即失败」仍按完整集合判定。不设或 0/1 时执行全部。
run_delta() {
  local target="$1"; shift
  local sel part=() part_count=0 i n k
  if [[ "$target" == lib ]]; then sel=(--lib); else sel=(--bin s_structure_session); fi
  IFS=/ read -r i n <<<"${CI_TEST_PART:-0/1}"
  for (( k = i; k < $#; k += n )); do
    part+=("${@:k+1:1}")
    part_count=$((part_count + 1))
  done
  echo "feature_delta target=$target part=$i/$n run=$part_count of $#"
  (( part_count == 0 )) && return 0
  local cmd=(env)
  if [[ "$target" == bin ]]; then
    cmd+=(CARGO_PROFILE_DEV_OPT_LEVEL=1)
  fi
  "${cmd[@]}" cargo test --locked --features "$base_features,$feature" "${sel[@]}" --jobs "${CI_CARGO_JOBS:-1}" -- --exact "${part[@]}"
}

# #1875：双目标（lib+bin）时并行预编译基准 s_session 的 --lib 与 S bin（同一次 cargo 调度重叠前端/链接，
#   随后 --list 直接复用产物，输出逐行不变；CI_CARGO_JOBS=1 时自动退回串行）。单目标时 list_tests 一步直编即可。
if (( seen_lib == 1 && seen_bin == 1 )); then
  cargo test --locked --features "$base_features" --lib --bin s_structure_session --jobs "${CI_CARGO_JOBS:-1}" --no-run
fi

total=0
for target in "${targets[@]}"; do
  if [[ "$target" == lib ]]; then
    selector=(--lib)
  else
    selector=(--bin s_structure_session)
  fi
  list_tests "$base_features" "$work/$target.base" "${selector[@]}"
  list_tests "$base_features,$feature" "$work/$target.feature" "${selector[@]}"
  LC_ALL=C comm -13 "$work/$target.base" "$work/$target.feature" >"$work/$target.delta"
  removed="$(LC_ALL=C comm -23 "$work/$target.base" "$work/$target.feature" | wc -l | tr -d ' ')"
  count="$(wc -l <"$work/$target.delta" | tr -d ' ')"
  echo "feature_delta target=$target feature=$feature base=$(wc -l <"$work/$target.base" | tr -d ' ') with_feature=$(wc -l <"$work/$target.feature" | tr -d ' ') delta=$count removed=$removed"
  if (( removed != 0 )); then
    echo "::error title=Feature removes tests::$feature removed $removed tests from $target" >&2
    exit 1
  fi
  if (( count > 0 )); then
    names=()
    skipped=0
    while IFS= read -r name; do
      if [[ -n "$skip_file" ]] && grep -Fxq -- "$target $name" "$skip_file"; then
        skipped=$((skipped + 1))
        continue
      fi
      names+=("$name")
    done <"$work/$target.delta"
    echo "feature_delta target=$target skipped_elsewhere=$skipped"
    run_delta "$target" "${names[@]+"${names[@]}"}"
  fi
  total=$(( total + count ))
done
if (( total == 0 )); then
  echo "::error title=Empty feature delta::$feature compiled no additional tests; nothing was executed" >&2
  exit 1
fi
