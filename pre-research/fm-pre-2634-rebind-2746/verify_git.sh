#!/usr/bin/env bash
set -u
set -o pipefail

ROOT=/var/tmp/fm-pre-2634-rebind-2746
GIT_DIR="$ROOT/repo/.git"
OUT="$ROOT/evidence"
VB=be33c71054fd4473c18ef4f9968ebc760bcebbd5
VH=2c67218f854db66703fcad8676a7aec9ddb7bd4d
NB=1003df70fb14f6b63fd1eb06b862ffc1f16fc607
NH=212f5b53a0d28aa77d9e3758b81ea7075792da1c
G=(git --git-dir="$GIT_DIR")
mkdir -p "$OUT"

ancestor() {
  local label=$1
  local left=$2
  local right=$3
  printf '\n[谱系] %s: git merge-base --is-ancestor %s %s\n' "$label" "$left" "$right"
  "${G[@]}" merge-base --is-ancestor "$left" "$right"
  local rc=$?
  printf 'exit_code=%s\n' "$rc"
}

ancestor verified_base_to_verified_head "$VB" "$VH"
ancestor verified_head_to_new_head "$VH" "$NH"
ancestor new_base_to_new_head "$NB" "$NH"
ancestor verified_base_to_new_base "$VB" "$NB"

printf '\n[谱系] git ls-remote origin refs/heads/main\n'
CURRENT_MAIN=$("${G[@]}" ls-remote origin refs/heads/main | awk 'NR==1 {print $1}')
LS_REMOTE_RC=$?
printf 'current_main=%s\nexit_code=%s\n' "$CURRENT_MAIN" "$LS_REMOTE_RC"
"${G[@]}" cat-file -e "${CURRENT_MAIN}^{commit}"
CAT_RC=$?
printf 'current_main_object_exit_code=%s\n' "$CAT_RC"
if [ "$CAT_RC" -eq 0 ]; then
  ancestor new_base_to_current_main "$NB" "$CURRENT_MAIN"
fi

printf '\n[PR字节] git diff --name-only new_base new_head\n'
"${G[@]}" diff --name-only "$NB" "$NH" > "$OUT/new_names.txt"
NEW_NAMES_RC=$?
cat "$OUT/new_names.txt"
printf 'exit_code=%s\n' "$NEW_NAMES_RC"
printf '\n[PR字节] git diff --name-only verified_base verified_head\n'
"${G[@]}" diff --name-only "$VB" "$VH" > "$OUT/verified_names.txt"
VERIFIED_NAMES_RC=$?
cat "$OUT/verified_names.txt"
printf 'exit_code=%s\n' "$VERIFIED_NAMES_RC"
cmp -s "$OUT/new_names.txt" "$OUT/verified_names.txt"
printf 'name_lists_cmp_exit_code=%s\n' "$?"

printf '\n[PR字节] 排除台账的 raw diff 对拍\n'
"${G[@]}" diff --raw --no-renames --no-abbrev "$NB" "$NH" -- . ':!formal_lab/ledger.jsonl' > "$OUT/new_raw_no_ledger.txt"
NEW_RAW_RC=$?
"${G[@]}" diff --raw --no-renames --no-abbrev "$VB" "$VH" -- . ':!formal_lab/ledger.jsonl' > "$OUT/verified_raw_no_ledger.txt"
VERIFIED_RAW_RC=$?
printf 'new_raw_exit_code=%s\nverified_raw_exit_code=%s\n' "$NEW_RAW_RC" "$VERIFIED_RAW_RC"
cmp -s "$OUT/new_raw_no_ledger.txt" "$OUT/verified_raw_no_ledger.txt"
RAW_CMP_RC=$?
printf 'raw_cmp_exit_code=%s\n' "$RAW_CMP_RC"
if [ "$RAW_CMP_RC" -ne 0 ]; then
  diff -u "$OUT/verified_raw_no_ledger.txt" "$OUT/new_raw_no_ledger.txt"
fi

printf '\n[台账差分] 提取删除行与新增行\n'
"${G[@]}" diff --unified=0 --no-color "$NB" "$NH" -- formal_lab/ledger.jsonl > "$OUT/new_ledger.diff"
NEW_LEDGER_DIFF_RC=$?
"${G[@]}" diff --unified=0 --no-color "$VB" "$VH" -- formal_lab/ledger.jsonl > "$OUT/verified_ledger.diff"
VERIFIED_LEDGER_DIFF_RC=$?
awk 'substr($0,1,1)=="-" && substr($0,1,3)!="---" {print substr($0,2)}' "$OUT/new_ledger.diff" > "$OUT/new_ledger_deleted.txt"
awk 'substr($0,1,1)=="+" && substr($0,1,3)!="+++" {print substr($0,2)}' "$OUT/new_ledger.diff" > "$OUT/new_ledger_added.txt"
awk 'substr($0,1,1)=="+" && substr($0,1,3)!="+++" {print substr($0,2)}' "$OUT/verified_ledger.diff" > "$OUT/verified_ledger_added.txt"
LC_ALL=C sort "$OUT/new_ledger_added.txt" > "$OUT/new_ledger_added.sorted.txt"
LC_ALL=C sort "$OUT/verified_ledger_added.txt" > "$OUT/verified_ledger_added.sorted.txt"
printf 'new_ledger_diff_exit_code=%s\nverified_ledger_diff_exit_code=%s\n' "$NEW_LEDGER_DIFF_RC" "$VERIFIED_LEDGER_DIFF_RC"
printf 'new_deleted_lines=%s\nnew_added_lines=%s\nverified_added_lines=%s\n' "$(wc -l < "$OUT/new_ledger_deleted.txt" | tr -d ' ')" "$(wc -l < "$OUT/new_ledger_added.txt" | tr -d ' ')" "$(wc -l < "$OUT/verified_ledger_added.txt" | tr -d ' ')"
cmp -s "$OUT/new_ledger_added.sorted.txt" "$OUT/verified_ledger_added.sorted.txt"
LEDGER_ADD_CMP_RC=$?
printf 'sorted_added_lines_cmp_exit_code=%s\n' "$LEDGER_ADD_CMP_RC"
if [ "$LEDGER_ADD_CMP_RC" -ne 0 ]; then
  diff -u "$OUT/verified_ledger_added.sorted.txt" "$OUT/new_ledger_added.sorted.txt"
fi

printf '\n[patch-id] git diff ... | git patch-id --stable\n'
NEW_PATCH_ID=$("${G[@]}" diff "$NB" "$NH" | git patch-id --stable | awk 'NR==1 {print $1}')
NEW_PATCH_RC=$?
VERIFIED_PATCH_ID=$("${G[@]}" diff "$VB" "$VH" | git patch-id --stable | awk 'NR==1 {print $1}')
VERIFIED_PATCH_RC=$?
printf 'new_patch_id=%s\nnew_patch_pipeline_exit_code=%s\nverified_patch_id=%s\nverified_patch_pipeline_exit_code=%s\n' "$NEW_PATCH_ID" "$NEW_PATCH_RC" "$VERIFIED_PATCH_ID" "$VERIFIED_PATCH_RC"

printf '\n[主干形式化] scripts 与两个 workflow 的改动路径\n'
"${G[@]}" diff --name-only "$VB" "$NB" -- scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml > "$OUT/base_forbidden_paths.txt"
BASE_PATHS_RC=$?
cat "$OUT/base_forbidden_paths.txt"
printf 'exit_code=%s\nlines=%s\n' "$BASE_PATHS_RC" "$(wc -l < "$OUT/base_forbidden_paths.txt" | tr -d ' ')"

printf '\n[主干形式化] formal_math 非新增改动路径\n'
"${G[@]}" diff --name-only --diff-filter=MDRT "$VB" "$NB" -- formal_math > "$OUT/base_formal_math_mdrt.txt"
FORMAL_MATH_RC=$?
cat "$OUT/base_formal_math_mdrt.txt"
printf 'exit_code=%s\nlines=%s\n' "$FORMAL_MATH_RC" "$(wc -l < "$OUT/base_formal_math_mdrt.txt" | tr -d ' ')"

printf '\n[主干研究库] git log --format=%%H verified_base..new_base -- formal_lab\n'
"${G[@]}" log --format=%H "$VB..$NB" -- formal_lab > "$OUT/base_formal_lab_commits.txt"
BASE_LOG_RC=$?
cat "$OUT/base_formal_lab_commits.txt"
printf 'exit_code=%s\n' "$BASE_LOG_RC"
printf '%s\n' \
  1dc6713610aad0afd611dc88a90defd18c2372b2 \
  40c5bb24a196d9af407740481f090f3783362a25 \
  f6fd3a17b2f73bc62a7697c926e8535fafcc2207 | LC_ALL=C sort > "$OUT/expected_formal_lab_commits.sorted.txt"
LC_ALL=C sort "$OUT/base_formal_lab_commits.txt" > "$OUT/base_formal_lab_commits.sorted.txt"
cmp -s "$OUT/expected_formal_lab_commits.sorted.txt" "$OUT/base_formal_lab_commits.sorted.txt"
printf 'formal_lab_commit_set_cmp_exit_code=%s\n' "$?"

printf '\n[输出] new_head 与 new_base 台账\n'
"${G[@]}" show "$NH:formal_lab/ledger.jsonl" > "$OUT/ledger_new_head.jsonl"
printf 'new_head_ledger_show_exit_code=%s\n' "$?"
"${G[@]}" show "$NB:formal_lab/ledger.jsonl" > "$OUT/ledger_new_base.jsonl"
printf 'new_base_ledger_show_exit_code=%s\n' "$?"
printf 'new_head_lines=%s\nnew_base_lines=%s\n' "$(wc -l < "$OUT/ledger_new_head.jsonl" | tr -d ' ')" "$(wc -l < "$OUT/ledger_new_base.jsonl" | tr -d ' ')"
