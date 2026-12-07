#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
repo=Newchanlun/NewChanlun
for pair in '2597 7486101150' '2555 7470586337' '2296 7482176753'; do
  read -r n id <<< "$pair"
  gh api "repos/$repo/issues/comments/$id" --jq '.html_url+"\n\n"+.body' > "logs/结论$n.md"
done
gh api "repos/$repo/issues/2476" --jq '.html_url+"\n\n"+.title+"\n\n"+.body' >logs/裁定2476.md
gh api --paginate "repos/$repo/issues/2476/comments?per_page=100" --jq '.[] | .html_url+"\n\n"+.body+"\n"' >>logs/裁定2476.md
a=4f151271be6c716cac7cea797d02f02b5a54b4cd
h=dacdab9ead1f96e4abd55bf39a8cc9207fd17d37
paths=(formal_math/statement-lock.json formal_math/Chan/Defs formal_math/Chan/Hypotheses formal_math/Chan/Audit/Literal formal_math/formalization.yaml formal_math/HISTORY.md)
git -C checkout diff --no-ext-diff --no-textconv --unified=1 "$a" "$h" -- "${paths[@]}" >logs/冻结差分.txt
git -C checkout diff --numstat "$a" "$h" -- "${paths[@]}" >logs/差分统计.txt
git -C checkout log --first-parent --reverse --format='提交 %H %s' --name-only "$a..$h" >logs/区间路径.txt
