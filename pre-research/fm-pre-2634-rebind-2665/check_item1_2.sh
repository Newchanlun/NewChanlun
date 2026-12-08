#!/usr/bin/env bash
set -u

REPO=/var/tmp/fm-pre-2634-rebind-2665/repo
VERIFIED_BASE=c5bd33b8445ed64567cadea0ccde83326f3b290a
VERIFIED_HEAD=1c3c711ff5284e4aac03405b0d32e914f3c51709
NEW_BASE=fab255327932ae0df0fc1a72d2d60ed19b86da2b
NEW_HEAD=6791ac5798a6eeb72720beafa5fb1c03445d801e

cd "$REPO" || exit 1

echo "=== Item 1: Lineage ==="
for pair in \
  "$VERIFIED_BASE:$VERIFIED_HEAD:verified_base->verified_head" \
  "$VERIFIED_HEAD:$NEW_HEAD:verified_head->new_head" \
  "$NEW_BASE:$NEW_HEAD:new_base->new_head" \
  "$VERIFIED_BASE:$NEW_BASE:verified_base->new_base"; do
  IFS=: read -r anc desc label <<< "$pair"
  git merge-base --is-ancestor "$anc" "$desc"
  rc=$?
  echo "is-ancestor $label: rc=$rc"
done

echo "--- ls-remote origin refs/heads/main ---"
remote_main=$(git ls-remote origin refs/heads/main)
rc_ls=$?
echo "ls-remote rc=$rc_ls output=$remote_main"

echo "--- ls-remote origin refs/pull/2665/head ---"
remote_pr=$(git ls-remote origin refs/pull/2665/head)
echo "ls-remote pr=$remote_pr"

echo "--- patch-id (new_base..new_head) ---"
patch_id=$(git diff "$NEW_BASE" "$NEW_HEAD" | git patch-id --stable)
echo "patch_id=$patch_id"

echo "=== Item 2: Code Diff ==="
t_vh=$(git rev-parse "${VERIFIED_HEAD}:formal_lab/tools")
t_nh=$(git rev-parse "${NEW_HEAD}:formal_lab/tools")
echo "verified_head:formal_lab/tools = $t_vh"
echo "new_head:formal_lab/tools      = $t_nh"
if [ "$t_vh" = "$t_nh" ]; then
  echo "tools_tree_equal=YES"
else
  echo "tools_tree_equal=NO"
fi

git diff --quiet "$VERIFIED_HEAD" "$NEW_HEAD" -- formal_lab/README.md
echo "readme_diff_rc=$?"

git diff --quiet "$NEW_BASE" "$NEW_HEAD" -- formal_lab/ChanLab formal_lab/ChanLabTools
echo "chanlab_and_tools_diff_vs_new_base_rc=$?"

echo "--- full name-status new_base..new_head ---"
git diff --name-status "$NEW_BASE" "$NEW_HEAD"

echo "--- full name-status verified_head..new_head ---"
git diff --name-status "$VERIFIED_HEAD" "$NEW_HEAD"
