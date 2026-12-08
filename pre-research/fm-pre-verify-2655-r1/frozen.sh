#!/bin/bash
# 在 Orb 内运行：只取冻结目录顶层文件，重验 SHA256SUMS
export GIT_PAGER=cat
T=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1
cd /var/tmp/fm-pre-verify-2655-r1/repo || exit 1
C=ea20edf92a9d14edf411a027c41653b8a537ed86
rm -rf $T/frozen && mkdir -p $T/frozen $T/frozen-sub
for f in $(git ls-tree --name-only $C pack/w4-stmts/ | grep -v '/briefs$' | grep -v '/draft$'); do
  git show $C:$f > $T/frozen/$(basename $f) || echo "FAIL $f"
done
git ls-tree -r --name-only $C pack/w4-stmts/ | grep -E '/(draft|briefs)/' | grep -E '(21|31|40c|2655)'
for f in $(git ls-tree -r --name-only $C pack/w4-stmts/draft/ | grep -E 'Fm(21|31|40c)'); do
  git show $C:$f > $T/frozen-sub/$(basename $f) || echo "FAIL $f"
done
cd $T/frozen && sha256sum -c SHA256SUMS
echo "SUMS_EXIT=$?"
ls -la $T/frozen $T/frozen-sub
