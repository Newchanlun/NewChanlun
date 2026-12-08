set -e
d=/var/tmp/fm-pre-w4-cex-fm21
cd "$d"
lib="$d/repo/formal_math/.lake/build/lib/lean"
for f in Fm21Stmts Fm21Witnesses; do
 bash run.sh --root="$d" -o "$lib/$f.olean" "$d/$f.lean"
done
