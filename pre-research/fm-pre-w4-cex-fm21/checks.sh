set -u
d=/var/tmp/fm-pre-w4-cex-fm21
cd "$d"
for f in Fm21Stmts CheckWitness Probe_rfl Probe_decide Probe_simp Probe_omega Probe_grind Probe_aesop; do
 bash run.sh "$d/$f.lean" > "$f.log" 2>&1
 echo "$f $?" >> codes.log
done
