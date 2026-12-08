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
# #1875：CI_DELTA_BASE_FEATURES（可选，默认 s_session）允许在保证必含 s_session 且非预构建模式的前提下
#   附加只减编译面、不改 delta 集合的测试窄库 feature（如 s_content_slim_lib_testonly）；非法值 fail-closed 退出 64。
readonly base_features_explicit="${CI_DELTA_BASE_FEATURES+1}"
readonly base_features="${CI_DELTA_BASE_FEATURES-s_session}"
if ! [[ "$base_features" =~ ^[A-Za-z0-9_]+(,[A-Za-z0-9_]+)*$ ]]; then
  echo "::error title=Invalid CI_DELTA_BASE_FEATURES::CI_DELTA_BASE_FEATURES must be a comma-separated feature list (got '$base_features')" >&2
  exit 64
fi
if [[ ",$base_features," != *",s_session,"* ]]; then
  echo "::error title=Invalid CI_DELTA_BASE_FEATURES::CI_DELTA_BASE_FEATURES must include s_session (got '$base_features')" >&2
  exit 64
fi
if [[ ",$base_features," == *",$feature,"* ]]; then
  echo "::error title=Invalid CI_DELTA_BASE_FEATURES::CI_DELTA_BASE_FEATURES must not already include target feature '$feature' (got '$base_features')" >&2
  exit 64
fi
# #1875：CI_DELTA_SKIP_FILE（可选）每行「<lib|bin> <测试全名>」，列出同一 CI 内另有作业以相同 features 逐名精确执行的测试
#   （同为 dev 档，但对方依赖优化级别与进程模型不同：每条单独进程、--exact），这里不再重复执行。
#   「新增集合为空即失败」与「特性移除测试」两道门仍按完整集合判定；跳过条数写进日志。
readonly skip_file="${CI_DELTA_SKIP_FILE:-}"
if [[ -n "$skip_file" && ! -r "$skip_file" ]]; then
  echo "::error title=Feature delta skip list unreadable::$skip_file" >&2
  exit 1
fi
# #1875：CI_DELTA_WEIGHTS_FILE（可选）供 test-shard.py plan 按实测耗时做 LPT 分片均衡；
#   权重只管均衡不管覆盖，test-shard.py 当场断言两两不交且并集 == 全部待执行集合。
readonly weights_file="${CI_DELTA_WEIGHTS_FILE:-}"
if [[ -n "$weights_file" && ! -r "$weights_file" ]]; then
  echo "::error title=Feature delta weights file unreadable::$weights_file" >&2
  exit 1
fi
readonly script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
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

# #1875：预构建 bin 模式（供 rust-build-s-native-bin -> rust-test-s-native 分片复跑，只编一次、多片并行执行）。
#   三者须同时提供或同时留空，仅支持 CI_DELTA_TARGETS=bin；执行前当场重跑 prebuilt bin --list 并与
#   CI_DELTA_FEATURE_LIST 逐字节核对，防漂移/篡改。
readonly prebuilt_bin="${CI_DELTA_PREBUILT_BIN:-}"
readonly prebuilt_base_list="${CI_DELTA_BASE_LIST:-}"
readonly prebuilt_feature_list="${CI_DELTA_FEATURE_LIST:-}"
readonly heavy_prebuilt_bin="${CI_DELTA_HEAVY_PREBUILT_BIN:-}"
readonly heavy_prebuilt_list="${CI_DELTA_HEAVY_LIST:-}"
readonly light_weight_scale="${CI_DELTA_LIGHT_WEIGHT_SCALE:-1.0}"
prebuilt_mode=0
dual_prebuilt_mode=0
if [[ -n "$prebuilt_bin" || -n "$prebuilt_base_list" || -n "$prebuilt_feature_list" ]]; then
  if [[ -z "$prebuilt_bin" || -z "$prebuilt_base_list" || -z "$prebuilt_feature_list" ]]; then
    echo "::error title=Incomplete prebuilt delta configuration::CI_DELTA_PREBUILT_BIN, CI_DELTA_BASE_LIST, and CI_DELTA_FEATURE_LIST must all be set together" >&2
    exit 64
  fi
  if [[ "$targets_spec" != "bin" ]]; then
    echo "::error title=Invalid prebuilt delta targets::prebuilt mode requires CI_DELTA_TARGETS=bin (got '$targets_spec')" >&2
    exit 64
  fi
  if [[ -n "$base_features_explicit" ]]; then
    echo "::error title=Invalid prebuilt delta base features::CI_DELTA_BASE_FEATURES cannot be set in prebuilt mode" >&2
    exit 64
  fi
  if [[ ! -f "$prebuilt_bin" || ! -x "$prebuilt_bin" ]]; then
    echo "::error title=Prebuilt test binary missing or not executable::$prebuilt_bin" >&2
    exit 1
  fi
  if [[ ! -r "$prebuilt_base_list" || ! -s "$prebuilt_base_list" ]]; then
    echo "::error title=Prebuilt base test list missing or empty::$prebuilt_base_list" >&2
    exit 1
  fi
  if [[ ! -r "$prebuilt_feature_list" || ! -s "$prebuilt_feature_list" ]]; then
    echo "::error title=Prebuilt feature test list missing or empty::$prebuilt_feature_list" >&2
    exit 1
  fi
  prebuilt_mode=1
fi
if [[ -n "$heavy_prebuilt_bin" || -n "$heavy_prebuilt_list" ]]; then
  if (( prebuilt_mode != 1 )); then
    echo "::error title=Invalid dual prebuilt delta configuration::CI_DELTA_HEAVY_PREBUILT_BIN and CI_DELTA_HEAVY_LIST require prebuilt mode" >&2
    exit 64
  fi
  if [[ -z "$heavy_prebuilt_bin" || -z "$heavy_prebuilt_list" ]]; then
    echo "::error title=Incomplete dual prebuilt delta configuration::CI_DELTA_HEAVY_PREBUILT_BIN and CI_DELTA_HEAVY_LIST must both be set" >&2
    exit 64
  fi
  if [[ ! -f "$heavy_prebuilt_bin" || ! -x "$heavy_prebuilt_bin" ]]; then
    echo "::error title=Prebuilt heavy test binary missing or not executable::$heavy_prebuilt_bin" >&2
    exit 1
  fi
  if [[ ! -r "$heavy_prebuilt_list" || ! -s "$heavy_prebuilt_list" ]]; then
    echo "::error title=Prebuilt heavy test list missing or empty::$heavy_prebuilt_list" >&2
    exit 1
  fi
  dual_prebuilt_mode=1
fi

readonly allow_subset_base="${CI_DELTA_ALLOW_SUBSET_BASE:-0}"
case "$allow_subset_base" in
  0|1) ;;
  *)
    echo "::error title=Invalid CI_DELTA_ALLOW_SUBSET_BASE::CI_DELTA_ALLOW_SUBSET_BASE must be '0' or '1' (got '$allow_subset_base')" >&2
    exit 64
    ;;
esac
if [[ "$allow_subset_base" == "1" && "$prebuilt_mode" != "1" ]]; then
  echo "::error title=Invalid CI_DELTA_ALLOW_SUBSET_BASE::CI_DELTA_ALLOW_SUBSET_BASE=1 is only allowed in prebuilt mode" >&2
  exit 64
fi

readonly test_part_spec="${CI_TEST_PART:-0/1}"
if ! [[ "$test_part_spec" =~ ^[0-9]+/[0-9]+$ ]]; then
  echo "::error title=Invalid CI_TEST_PART::CI_TEST_PART must be 'i/N' (got '$test_part_spec')" >&2
  exit 64
fi
IFS=/ read -r test_part_i test_part_n <<<"$test_part_spec"
if (( 10#$test_part_n < 1 || 10#$test_part_i >= 10#$test_part_n )); then
  echo "::error title=Invalid CI_TEST_PART::expected 0 <= i < N with N >= 1 (got '$test_part_spec')" >&2
  exit 64
fi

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
  i=$((10#$test_part_i))
  n=$((10#$test_part_n))
  local shard_extra=()
  if (( dual_prebuilt_mode == 1 )); then
    shard_extra=(--heavy-list "$work/$target.heavy" --light-weight-scale "$light_weight_scale")
  fi
  if [[ -n "$weights_file" && $# -gt 0 ]]; then
    local plan_out="$work/$target.part.$i.$n.txt"
    printf '%s\n' "$@" | python3 "$script_dir/test-shard.py" plan \
      --index "$i" --count "$n" --weights "$weights_file" "${shard_extra[@]+"${shard_extra[@]}"}" >"$plan_out"
    while IFS= read -r name; do
      [[ -n "$name" ]] || continue
      part+=("$name")
      part_count=$((part_count + 1))
    done <"$plan_out"
  else
    for (( k = i; k < $#; k += n )); do
      part+=("${@:k+1:1}")
      part_count=$((part_count + 1))
    done
  fi
  echo "feature_delta target=$target part=$i/$n run=$part_count of $#"
  (( part_count == 0 )) && return 0
  if (( prebuilt_mode == 1 )); then
    local threads="${RUST_TEST_THREADS:-1}"
    if (( dual_prebuilt_mode == 1 )); then
      local head_test=""
      if [[ -n "$weights_file" && "$part_count" -gt 1 && "$threads" =~ ^[0-9]+$ ]] && (( 10#$threads >= 2 )); then
        head_test="$(printf '%s\n' "${part[@]}" | python3 "$script_dir/test-shard.py" head --weights "$weights_file" --min-weight 10.0 "${shard_extra[@]+"${shard_extra[@]}"}")"
      fi
      local rest_heavy=() rest_light=() item head_bin=""
      for item in "${part[@]}"; do
        if [[ -n "$head_test" && "$item" == "$head_test" ]]; then
          if grep -Fxq -- "$item" "$work/$target.heavy"; then
            head_bin="$heavy_prebuilt_bin"
          else
            head_bin="$prebuilt_bin"
          fi
          continue
        fi
        if grep -Fxq -- "$item" "$work/$target.heavy"; then
          rest_heavy+=("$item")
        else
          rest_light+=("$item")
        fi
      done
      local expected_rest="$part_count"
      if [[ -n "$head_test" ]]; then
        expected_rest=$(( part_count - 1 ))
      fi
      if (( ${#rest_heavy[@]} + ${#rest_light[@]} != expected_rest )) || [[ -n "$head_test" && -z "$head_bin" ]]; then
        echo "::error title=Dual prebuilt partition mismatch::head=$head_test part_count=$part_count heavy=${#rest_heavy[@]} light=${#rest_light[@]}" >&2
        return 1
      fi
      if [[ -n "$head_test" ]]; then
        local rest_threads=$(( 10#$threads - 1 ))
        local head_done_file="$work/$target.head_done"
        rm -f "$head_done_file"
        local pid_head rc_head=0 rc_rh=0 rc_rl1=0 rc_rl2=0
        echo "feature_delta dual_head_start target=$target part=$i/$n head=$head_test head_heavy=$([[ "$head_bin" == "$heavy_prebuilt_bin" ]] && echo 1 || echo 0) rest_heavy=${#rest_heavy[@]} rest_light=${#rest_light[@]} threads=1+$rest_threads"
        (
          rc=0
          CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS=1 "$head_bin" --exact "$head_test" || rc=$?
          : > "$head_done_file"
          exit "$rc"
        ) &
        pid_head=$!
        if (( ${#rest_heavy[@]} > 0 )); then
          local heavy_thr="$rest_threads"
          [[ -f "$head_done_file" ]] && heavy_thr="$threads"
          CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS="$heavy_thr" "$heavy_prebuilt_bin" --exact "${rest_heavy[@]}" || rc_rh=$?
        fi
        if (( ${#rest_light[@]} > 0 )); then
          if [[ -f "$head_done_file" ]]; then
            CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS="$threads" "$prebuilt_bin" --exact "${rest_light[@]}" || rc_rl1=$?
          elif (( ${#rest_light[@]} >= 4 )); then
            local split_n=$(( (${#rest_light[@]} + 2) / 3 ))
            CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS="$rest_threads" "$prebuilt_bin" --exact "${rest_light[@]:0:$split_n}" || rc_rl1=$?
            local tail_thr="$rest_threads"
            [[ -f "$head_done_file" ]] && tail_thr="$threads"
            CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS="$tail_thr" "$prebuilt_bin" --exact "${rest_light[@]:$split_n}" || rc_rl2=$?
          else
            CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS="$rest_threads" "$prebuilt_bin" --exact "${rest_light[@]}" || rc_rl1=$?
          fi
        fi
        wait "$pid_head" || rc_head=$?
        if (( rc_head != 0 )); then return "$rc_head"; fi
        if (( rc_rh != 0 )); then return "$rc_rh"; fi
        if (( rc_rl1 != 0 )); then return "$rc_rl1"; fi
        return "$rc_rl2"
      fi
      local rc_h=0 rc_l=0
      echo "feature_delta dual_run target=$target part=$i/$n heavy=${#rest_heavy[@]} light=${#rest_light[@]}"
      if (( ${#rest_heavy[@]} > 0 )); then
        CARGO_MANIFEST_DIR="$PWD" "$heavy_prebuilt_bin" --exact "${rest_heavy[@]}" || rc_h=$?
      fi
      if (( ${#rest_light[@]} > 0 )); then
        CARGO_MANIFEST_DIR="$PWD" "$prebuilt_bin" --exact "${rest_light[@]}" || rc_l=$?
      fi
      if (( rc_h != 0 )); then return "$rc_h"; fi
      return "$rc_l"
    fi
    if [[ -n "$weights_file" && "$part_count" -gt 1 && "$threads" =~ ^[0-9]+$ ]] && (( 10#$threads >= 2 )); then
      local head_test
      head_test="$(printf '%s\n' "${part[@]}" | python3 "$script_dir/test-shard.py" head --weights "$weights_file" --min-weight 10.0)"
      if [[ -n "$head_test" ]]; then
        local rest_part=() item rest_threads pid_head pid_rest rc_head=0 rc_rest=0
        for item in "${part[@]}"; do
          if [[ "$item" != "$head_test" ]]; then
            rest_part+=("$item")
          fi
        done
        if (( ${#rest_part[@]} != part_count - 1 )); then
          echo "::error title=Head-start partition mismatch::head=$head_test part_count=$part_count rest=${#rest_part[@]}" >&2
          return 1
        fi
        rest_threads=$(( 10#$threads - 1 ))
        echo "feature_delta head_start target=$target part=$i/$n head=$head_test threads=1+$rest_threads"
        CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS=1 "$prebuilt_bin" --exact "$head_test" &
        pid_head=$!
        CARGO_MANIFEST_DIR="$PWD" RUST_TEST_THREADS="$rest_threads" "$prebuilt_bin" --exact "${rest_part[@]}" &
        pid_rest=$!
        wait "$pid_head" || rc_head=$?
        wait "$pid_rest" || rc_rest=$?
        if (( rc_head != 0 )); then
          return "$rc_head"
        fi
        return "$rc_rest"
      fi
    fi
    CARGO_MANIFEST_DIR="$PWD" "$prebuilt_bin" --exact "${part[@]}"
    return $?
  fi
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
  if (( prebuilt_mode == 1 )); then
    LC_ALL=C sort "$prebuilt_base_list" >"$work/$target.base.sorted"
    if ! cmp -s "$prebuilt_base_list" "$work/$target.base.sorted"; then
      echo "::error title=Unsorted prebuilt base list::$prebuilt_base_list must be LC_ALL=C sorted" >&2
      exit 1
    fi
    cp "$prebuilt_base_list" "$work/$target.base"
    CARGO_MANIFEST_DIR="$PWD" "$prebuilt_bin" --list >"$work/$target.feature.raw"
    sed -n 's/: test$//p' "$work/$target.feature.raw" | LC_ALL=C sort >"$work/$target.feature"
    if ! cmp -s "$work/$target.feature" "$prebuilt_feature_list"; then
      echo "::error title=Prebuilt feature list mismatch::live --list from $prebuilt_bin differs from $prebuilt_feature_list" >&2
      exit 1
    fi
    if (( dual_prebuilt_mode == 1 )); then
      CARGO_MANIFEST_DIR="$PWD" "$heavy_prebuilt_bin" --list >"$work/$target.heavy.raw"
      sed -n 's/: test$//p' "$work/$target.heavy.raw" | LC_ALL=C sort >"$work/$target.heavy"
      if ! cmp -s "$work/$target.heavy" "$heavy_prebuilt_list"; then
        echo "::error title=Prebuilt heavy list mismatch::live --list from $heavy_prebuilt_bin differs from $heavy_prebuilt_list" >&2
        exit 1
      fi
      extra_heavy="$(LC_ALL=C comm -23 "$work/$target.heavy" "$work/$target.feature" | wc -l | tr -d ' ')"
      if (( extra_heavy != 0 )); then
        echo "::error title=Prebuilt heavy binary not subset of feature binary::extra=$extra_heavy" >&2
        exit 1
      fi
    fi
  else
    if [[ "$target" == lib ]]; then
      selector=(--lib)
    else
      selector=(--bin s_structure_session)
    fi
    list_tests "$base_features" "$work/$target.base" "${selector[@]}"
    list_tests "$base_features,$feature" "$work/$target.feature" "${selector[@]}"
  fi
  LC_ALL=C comm -13 "$work/$target.base" "$work/$target.feature" >"$work/$target.delta"
  removed="$(LC_ALL=C comm -23 "$work/$target.base" "$work/$target.feature" | wc -l | tr -d ' ')"
  count="$(wc -l <"$work/$target.delta" | tr -d ' ')"
  echo "feature_delta target=$target feature=$feature base=$(wc -l <"$work/$target.base" | tr -d ' ') with_feature=$(wc -l <"$work/$target.feature" | tr -d ' ') delta=$count removed=$removed"
  if (( removed != 0 )); then
    if [[ "$allow_subset_base" == "1" ]]; then
      echo "feature_delta target=$target subset_omitted_base=$removed (full-set base<=full & delta equality enforced by rust-test-s-native-coverage)"
    else
      echo "::error title=Feature removes tests::$feature removed $removed tests from $target" >&2
      exit 1
    fi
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
