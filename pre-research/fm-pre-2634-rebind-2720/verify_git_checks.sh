#!/usr/bin/env bash
set -u

REPO="/var/tmp/fm-pre-2634-rebind-2720/repo"
VERIFIED_BASE="6fd8e944a2048893c5fcc6058b3117702352b7b1"
VERIFIED_HEAD="a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4"
NEW_BASE="756a98e5e25f353bee28e1c98a4d694d57d88a51"
NEW_HEAD="6cedb9b0658b34e56d12c846653fa2ccbec2ac0a"
EXPECTED_PATCH_ID="fafc12951f56a699fa177f125c85ad0ae37acc5d"

export GIT_PAGER=cat

echo "=== [1] 谱系核验 ==="
git -C "$REPO" merge-base --is-ancestor "$VERIFIED_BASE" "$VERIFIED_HEAD"
echo "rc_vb_vh=$?"
git -C "$REPO" merge-base --is-ancestor "$VERIFIED_HEAD" "$NEW_HEAD"
echo "rc_vh_nh=$?"
git -C "$REPO" merge-base --is-ancestor "$NEW_BASE" "$NEW_HEAD"
echo "rc_nb_nh=$?"
git -C "$REPO" merge-base --is-ancestor "$VERIFIED_BASE" "$NEW_BASE"
echo "rc_vb_nb=$?"

REMOTE_MAIN_LINE="$(git -C "$REPO" ls-remote origin refs/heads/main)"
RC_LS_REMOTE=$?
echo "rc_ls_remote=$RC_LS_REMOTE"
echo "remote_main_line=$REMOTE_MAIN_LINE"
REMOTE_MAIN="$(printf '%s\n' "$REMOTE_MAIN_LINE" | awk '{print $1}')"
if [ -n "$REMOTE_MAIN" ]; then
  git -C "$REPO" fetch --quiet origin "$REMOTE_MAIN" >/dev/null 2>&1 || true
  git -C "$REPO" merge-base --is-ancestor "$NEW_BASE" "$REMOTE_MAIN"
  echo "rc_nb_rm=$?"
else
  echo "rc_nb_rm=1"
fi

echo ""
echo "=== [2] 改动面与 patch-id 核验 ==="
TMPDIR="/var/tmp/fm-pre-2634-rebind-2720/tmp_out"
mkdir -p "$TMPDIR"

git -C "$REPO" diff --name-only "$NEW_BASE" "$NEW_HEAD" > "$TMPDIR/new_names.txt"
echo "rc_new_names=$?"
git -C "$REPO" diff --name-only "$VERIFIED_BASE" "$VERIFIED_HEAD" > "$TMPDIR/ver_names.txt"
echo "rc_ver_names=$?"
cmp -s "$TMPDIR/new_names.txt" "$TMPDIR/ver_names.txt"
echo "rc_names_cmp=$?"
echo "--- PR changed files ---"
cat "$TMPDIR/new_names.txt"

git -C "$REPO" diff --raw --no-renames --no-abbrev "$NEW_BASE" "$NEW_HEAD" > "$TMPDIR/new_raw.txt"
echo "rc_new_raw=$?"
git -C "$REPO" diff --raw --no-renames --no-abbrev "$VERIFIED_BASE" "$VERIFIED_HEAD" > "$TMPDIR/ver_raw.txt"
echo "rc_ver_raw=$?"
cmp -s "$TMPDIR/new_raw.txt" "$TMPDIR/ver_raw.txt"
echo "rc_raw_cmp=$?"

NEW_PATCH_LINE="$(git -C "$REPO" diff "$NEW_BASE" "$NEW_HEAD" | git patch-id --stable)"
echo "rc_patch_id=$?"
echo "new_patch_line=$NEW_PATCH_LINE"
NEW_PATCH_ID="$(printf '%s\n' "$NEW_PATCH_LINE" | awk '{print $1}')"
if [ "$NEW_PATCH_ID" = "$EXPECTED_PATCH_ID" ]; then
  echo "patch_id_match=0"
else
  echo "patch_id_match=1"
fi

echo ""
echo "=== [3] 研究库、主线形式化及其工作流核验 ==="
SYNC_TOUCHED="$(git -C "$REPO" diff --name-only "$VERIFIED_BASE" "$NEW_BASE" -- formal_lab formal_math scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml)"
echo "rc_sync_touched=$?"
echo "sync_touched_count=$(printf '%s' "$SYNC_TOUCHED" | grep -c . || true)"
printf '%s\n' "$SYNC_TOUCHED"

NH_FL="$(git -C "$REPO" rev-parse --verify "$NEW_HEAD:formal_lab")"
echo "rc_nh_fl=$? tree=$NH_FL"
VH_FL="$(git -C "$REPO" rev-parse --verify "$VERIFIED_HEAD:formal_lab")"
echo "rc_vh_fl=$? tree=$VH_FL"
[ "$NH_FL" = "$VH_FL" ]
echo "fl_tree_match=$?"

NH_FM="$(git -C "$REPO" rev-parse --verify "$NEW_HEAD:formal_math")"
echo "rc_nh_fm=$? tree=$NH_FM"
VH_FM="$(git -C "$REPO" rev-parse --verify "$VERIFIED_HEAD:formal_math")"
echo "rc_vh_fm=$? tree=$VH_FM"
[ "$NH_FM" = "$VH_FM" ]
echo "fm_tree_match=$?"

echo ""
echo "=== [5] 台账核验 ==="
git -C "$REPO" show "$NEW_HEAD:formal_lab/ledger.jsonl" > "$TMPDIR/new_ledger.jsonl"
echo "rc_show_new_ledger=$?"
git -C "$REPO" show "$VERIFIED_HEAD:formal_lab/ledger.jsonl" > "$TMPDIR/ver_ledger.jsonl"
echo "rc_show_ver_ledger=$?"
NEW_LEDGER_LINES="$(wc -l < "$TMPDIR/new_ledger.jsonl" | tr -d ' ')"
echo "new_ledger_lines=$NEW_LEDGER_LINES"
cmp -s "$TMPDIR/new_ledger.jsonl" "$TMPDIR/ver_ledger.jsonl"
echo "rc_ledger_cmp=$?"

echo ""
echo "=== [6] 人工确认路径核验 ==="
git -C "$REPO" diff --name-only --no-renames "$VERIFIED_BASE" "$NEW_BASE" > "$TMPDIR/sync_paths.txt"
echo "rc_sync_paths=$?"
git -C "$REPO" diff --name-only --no-renames "$NEW_BASE" "$NEW_HEAD" > "$TMPDIR/pr_paths.txt"
echo "rc_pr_paths=$?"
cat "$TMPDIR/sync_paths.txt" "$TMPDIR/pr_paths.txt" | sort -u > "$TMPDIR/all_paths.txt"
echo "sync_paths_count=$(wc -l < "$TMPDIR/sync_paths.txt" | tr -d ' ')"
echo "pr_paths_count=$(wc -l < "$TMPDIR/pr_paths.txt" | tr -d ' ')"
echo "--- sync paths (verified_base..new_base) ---"
cat "$TMPDIR/sync_paths.txt"

TRADE_RE='^(rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$|rust/src/(economic_session|trading|funding_record)/|rust/src/funding_record\.rs$|trading_system/(live|execution)/|trading_system/config/broker_config\.py$|src/newchan/trading/|tws_margin_check\.py$|analysis/buy_28316_warrant\.py$)'
SECRET_RE='(\.(pem|key|p12|pfx|p8)$|(^|/)\.env(\.[^/]*)?$|(^|/)\.(envrc|netrc|npmrc|pypirc)$|(^|/)id_(rsa|ed25519|ecdsa|dsa)$|(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$)'

TRADE_HITS="$(grep -E "$TRADE_RE" "$TMPDIR/all_paths.txt" || true)"
SECRET_HITS="$(grep -iE "$SECRET_RE" "$TMPDIR/all_paths.txt" || true)"
echo "trade_hits_count=$(printf '%s' "$TRADE_HITS" | grep -c . || true)"
[ -n "$TRADE_HITS" ] && printf '%s\n' "$TRADE_HITS"
echo "secret_hits_count=$(printf '%s' "$SECRET_HITS" | grep -c . || true)"
[ -n "$SECRET_HITS" ] && printf '%s\n' "$SECRET_HITS"

echo ""
echo "=== [附加观察] 追平提交详情 ==="
git -C "$REPO" log --oneline --graph --parents -n 5 "$NEW_HEAD"
git -C "$REPO" log --oneline "$VERIFIED_BASE..$NEW_BASE"
