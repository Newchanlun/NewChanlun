#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-draft-fm31
export FM_TMPDIR="$PWD/.tmp"
source scripts/fm_env.sh
cd formal_math
out="$PWD/.lake/build/lib/lean"
lake env lean --version
if [ "${1:-}" = base ]; then
  for mod in Defs.Order.Bar Defs.Path.Symmetry Defs.Alt.Basic Defs.Order.IntervalAlg \
      Defs.Base.Kline Defs.Base.Fractal Defs.Path.History; do
    file="Chan/${mod//./\/}"
    mkdir -p "$out/${file%/*}"
    printf '编译 %s\n' "$file"
    lake env lean -o "$out/$file.olean" "$file.lean"
  done
  exit
fi
deliver=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm31
for name in Fm31Stmts Fm31Witnesses; do
  cp "$deliver/$name.lean" "$name.lean"
done
case "${1:-}" in
  stmts) lake env lean -o "$out/Fm31Stmts.olean" Fm31Stmts.lean ;;
  witnesses) lake env lean Fm31Witnesses.lean ;;
  audit)
    lake env lean -o "$out/Fm31Witnesses.olean" Fm31Witnesses.lean
    {
      printf 'import Fm31Witnesses\n'
      printf 'open ChanTest.FractalBasicsWitnesses\n'
      printf 'example : Nontrivial (Fin 2) := inferInstance\n'
      grep '^theorem ' Fm31Witnesses.lean | cut -d ' ' -f 2 | while IFS= read -r name; do
        printf '#print axioms %s\n' "$name"
      done
    } > Fm31AxiomAudit.lean
    lake env lean Fm31AxiomAudit.lean
    ;;
  *) lake env lean -o "$out/Fm31Stmts.olean" Fm31Stmts.lean
     lake env lean Fm31Witnesses.lean ;;
esac
