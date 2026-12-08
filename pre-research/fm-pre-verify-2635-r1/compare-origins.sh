set -eu
cd repo
git show 'c5fced1678b9b04233f8ec29bb8df8003f00de68:pre-research/fm-pre-w4-l1-fm20/REPORT.md' > ../early/L20.md
git show '3467efa24f37c5776632586142e5e44d770cdb84:pre-research/fm-pre-w4-cex-fm20/SourceTiming.lean' > ../early/SourceTiming.lean
git log origin/wip/fm-pre-research-mirror -1 --format='%H %s' -- pre-research/fm-pre-w4-l1-fm40b/REPORT.md
git log -1 --format='%H %s' origin/pack/w4-fm40b
git ls-tree -r 2128f2267a8d7f89f070e3595f865651ce8cd38b -- pack/w4-stmts | grep -E 'Fm(20|30|40a)(Frozen|Witnesses)'
git ls-tree -r d395dc1a1beaafa2acd56bb5c6edc16a023a3963 -- pack/w4-stmts | grep -E 'Fm(20|30|40a)(Frozen|Witnesses)'
for ref in $(git for-each-ref --format='%(refname)' refs/remotes/origin/proof/fm-w4-fm); do echo "$ref"; done
for ref in $(git branch -r --format='%(refname)' --list '*/proof/fm-w4-fm*'); do
  echo "$ref $(git rev-parse "$ref")"
  git diff --name-only "$ref^" "$ref" | while read -r fp; do test "$(git rev-parse "HEAD:$fp")" = "$(git rev-parse "$ref:$fp")"; echo "$fp 同 blob"; done
done
grep -En 'Chan.Proxy\.(Ema|MaArea|Macd)|Chan.Proxy\.' formal_math/statement-lock.json | head -3 || true
cd ../early
diff -u r2/Fm40bWitnesses.lean r3/StructImpulseWitnesses.lean || true
diff -u r2/Fm40bStmts.lean r3/StructImpulseBasics.lean || true
cat -n L40b.md | sed -n '1,23p;94,110p'
grep -nE '3858|3,858|草稿|轮|前次|中止' L20.md | head -10
head -32 L30.md
cmp r3/StructImpulseBasics.lean ../pack/pack/w4-stmts/Fm40bFrozen.lean
cmp r3/StructImpulseWitnesses.lean ../pack/pack/w4-stmts/Fm40bWitnesses.lean
cmp r3/StructImpulseWitnesses.lean ../repo/formal_math/ChanTest/StructImpulseWitnesses.lean
