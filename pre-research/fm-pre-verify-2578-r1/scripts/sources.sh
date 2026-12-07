#!/bin/bash
set -eu
r=Newchanlun/NewChanlun
gh api repos/$r/issues/2570 --jq .body >sources/2570.md
for pair in 2555:7470586337 2570:7474095436 2558:7472188702 2320:7471139765; do
 gh api repos/$r/issues/comments/${pair#*:} --jq .body >sources/${pair%:*}-comment.md
done
m=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
git -C "$m" ls-tree -r --name-only 2b75824e31e83c750132b6acb7589d73bf0a4ca0 pre-research/fm-pre-decl-ledger-b
git -C "$m" archive 2b75824e31e83c750132b6acb7589d73bf0a4ca0 pre-research/fm-pre-decl-ledger-b | tar -x -C sources
