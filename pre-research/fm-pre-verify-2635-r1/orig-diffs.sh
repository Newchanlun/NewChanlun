cd early
for p in Fm40bStmts.lean r1/Fm40bStmts.lean r2/Fm40bStmts.lean r3/StructImpulseBasics.lean; do echo "$p"; grep -c '^theorem' "$p"; done
diff -u Fm40bStmts.lean r1/Fm40bStmts.lean | grep -E '^[-+]theorem' || true
diff -u r1/Fm40bStmts.lean r2/Fm40bStmts.lean | grep -E '^[-+]theorem' || true
for pair in 'Fm40bWitnesses.lean r1/Fm40bWitnesses.lean' 'r1/Fm40bWitnesses.lean r2/Fm40bWitnesses.lean'; do
 set -- $pair
 diff -u "$1" "$2" | grep -E '^[-+]theorem' || true
done
cat -n Fm40bWitnesses.lean | tail -35
grep -n '草稿\|上轮\|上一轮\|旧\|中止\|重用\|复用' L30.md
grep -n '^theorem' SourceTiming.lean
for n in 20 30 40a; do
 diff -u Fm${n}Witnesses.lean ../pack/pack/w4-stmts/Fm${n}Witnesses.lean | grep -E '^[-+](/-|theorem|[^+-])' | head -35
 diff -u Fm${n}Stmts.lean ../pack/pack/w4-stmts/Fm${n}Frozen.lean | head -27
done
