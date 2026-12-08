set -euo pipefail
cd repo
for ref in $(git branch -r --format='%(refname)' --list '*/proof/fm-w4-fm*'); do
 for p in $(git diff --name-only 37cb70ab3d02c490e6c244e5d694de530c5bad6b "$ref"); do
   actual=$(git rev-parse "HEAD:$p")
   expected=$(git rev-parse "$ref:$p")
   test "$actual" = "$expected"
   echo "$p $actual"
 done
done
git rev-parse HEAD
git merge-base d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d HEAD
cd ../early
for p in 'Fm30Stmts.lean Fm30Frozen.lean' 'Fm30Witnesses.lean Fm30Witnesses.lean' 'Fm40aStmts.lean Fm40aFrozen.lean'; do
 set -- $p
 cmp "$1" "../pack/pack/w4-stmts/$2"; echo "$1 与 $2 相同"
done
cat -n ../repo/docs/chanlun/text/blog/054*.md | sed -n '12p;20p;24p;76p'
