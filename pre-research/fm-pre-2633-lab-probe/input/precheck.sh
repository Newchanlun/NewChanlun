#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
cd "$root/repo"
export GIT_AUTHOR_NAME=Probe GIT_COMMITTER_NAME=Probe
export GIT_AUTHOR_EMAIL=probe@example.invalid GIT_COMMITTER_EMAIL=probe@example.invalid
out="$root/logs/precheck.log"
if [[ ${1:-} ]]; then
  only=$1
  git switch --detach "$only"
  sed -n '1,/^fast_path=true/{p;}; /^fast_path=true$/{n;p;q;}' "$out" > "$root/lab-only.tmp"
  cp "$root/lab-only.tmp" "$out"
  heads=()
else
  : > "$out"
git sparse-checkout add formal_lab
mkdir -p formal_lab
cp "$root"/input/{lakefile.toml,ChanLab.lean} formal_lab/
cp formal_math/lean-toolchain formal_lab/lean-toolchain
git switch --detach "$base"
git add -- formal_lab
git -c core.hooksPath=/dev/null -c commit.gpgSign=false commit -m 'probe: lab only'
only=$(git rev-parse HEAD)
test "$(git diff --name-only "$base" "$only" | grep -vc '^formal_lab/')" -eq 0
heads=("$only")
fi
printf '仅新增研究库\n' >> formal_math/README.md
git add -- formal_math/README.md
git -c core.hooksPath=/dev/null -c commit.gpgSign=false commit -m 'probe: lab and formal math readme'
both=$(git rev-parse HEAD)
for head in "${heads[@]}" "$both"; do
  git diff --numstat "$base" "$head" >> "$out"
  for branch in lab/probe infra/probe proof/probe; do
    git branch -f "$branch" "$head"
    git switch "$branch"
    printf '\n命令：python3 -I formal_math/verification/precheck/precheck.py %s %s %s %s\n' "$PWD" "$base" "$head" "$branch" >> "$out"
    rc=0
    python3 -I formal_math/verification/precheck/precheck.py "$PWD" "$base" "$head" "$branch" >> "$out" 2>&1 || rc=$?
    printf '退出码：%s\n' "$rc" >> "$out"
  done
  printf '\n工作流快路：%s\n' "$head" >> "$out"
  rc=0
  bash formal_math/verification/ci/run_pr_gate.sh --phase preflight --mode pr --repo "$PWD" --base "$base" --head "$head" --branch lab/probe --output-file "$root/wf-out" >> "$out" 2>&1 || rc=$?
  cat "$root/wf-out" >> "$out"
  printf '退出码：%s\n' "$rc" >> "$out"
  : > "$root/wf-out"
done
git switch --detach "$base"
