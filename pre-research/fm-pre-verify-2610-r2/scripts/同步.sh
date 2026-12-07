#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
name=${PWD##*/}
dst=/Volumes/AgentStorage/fm/tmp/"$name"
mkdir "$dst"; mkdir "$dst/logs"
cp -R scripts "$dst/"
cp 核验.md PR正文.md 裁定.md "$dst/"
for f in logs/*.txt logs/*.json logs/*.log; do
  case "$f" in logs/复制.log) ;; *) cp "$f" "$dst/$f";; esac
done
/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "$PWD" | tee logs/镜像回执.txt
repo=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
sha=$(sed -n 's/^PUSHED .*sha=//p; s/^NO_CHANGES HEAD=//p' logs/镜像回执.txt)
ref=refs/heads/wip/fm-pre-research-mirror
remote=$(git -C "$repo" ls-remote origin "$ref" | cut -f1)
test "$sha" = "$remote"
for f in 核验.md PR正文.md logs/gate.log logs/检查.json scripts/核对.py; do
  git -C "$repo" show "$sha:pre-research/$name/$f" | cmp - "$f"
done
printf '远端 %s %s，报告、快照、闸门日志、检查及核对脚本与镜像对象逐字相同。\n' "$ref" "$remote" | tee -a logs/镜像回执.txt
