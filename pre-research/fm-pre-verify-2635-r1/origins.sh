set -eu
cd repo
m=3467efa24f37c5776632586142e5e44d770cdb84
p=pre-research
w=../early
for n in 20 30 40a; do
 for s in Stmts Witnesses; do
   git show "$m:$p/fm-pre-w4-cex-fm$n/Fm$n$s.lean" > "$w/Fm$n$s.lean"
 done
done
git show fadc7fd54bc2f654317ed33c0dc14a1c7eaf51ac:Fm40bStmts.lean > "$w/Original40b.lean"
cmp "$w/Original40b.lean" "$w/Fm40bStmts.lean"
git ls-tree -r --name-only origin/wip/fm-pre-research-mirror | grep -E 'fm-pre-w4-l1-fm(20|30|40a|40b)/.*(REPORT.md|build.log|round|response|MODEL|env)|/SourceTiming.lean|fm-pre-w4-shape-fm40b/.*(lean|REPORT.md)' | head -100
for n in 20 30 40a 40b; do
 git show "origin/wip/fm-pre-research-mirror:$p/fm-pre-w4-l1-fm$n/REPORT.md" > "$w/L$n.md" || true
done
for f in "$w"/L*.md; do echo "$f"; grep -niE '3858|3,858|第一轮|第二轮|不可证|实际模型|草稿|linarith|轮次|neon|52.*8' "$f" | head -18; done
grep -nE '3858|3,858|模型|草稿|轮' /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1/issue-2623.log | tail -16
git ls-tree -r origin/pack/w4-stmts --name-only | grep -E 'SUPP|Supp' | head -30
ls "$w/r2"
