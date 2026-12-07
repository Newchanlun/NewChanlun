#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
M=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
ref=refs/heads/wip/fm-pre-research-mirror
sha=$(sed -nE 's/^PUSHED .* sha=([0-9a-f]{40})$/\1/p; s/^NO_CHANGES HEAD=([0-9a-f]{40})$/\1/p' logs/published.txt)
test -n "$sha"
git -C "$M" ls-remote origin "$ref"
git -C "$M" ls-tree -r --name-only "$sha" pre-research/fm-pre-verify-2606-r1/ >logs/mirror-files.txt
gh api -H 'Accept: application/vnd.github.raw+json' "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-verify-2606-r1/核验.md?ref=$sha" | cmp - 核验.md
echo "已从远端逐字节读回核验报告：$sha"
