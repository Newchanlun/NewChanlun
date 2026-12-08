set -eu
cd /var/tmp/fm-pre-w4-draft-fm40c
export FM_TMPDIR="$PWD/tmp"
source scripts/fm_env.sh
cd formal_math
d="$(dirname "$0")"
cp "$d/Fm40cStmts.lean" "$d/Fm40cWitnesses.lean" .
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/Fm40cStmts.olean Fm40cStmts.lean
printf '%s\n' '陈述类型检查退出 0'
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/build/lib/lean/Fm40cWitnesses.olean Fm40cWitnesses.lean
printf '%s\n' '见证类型检查退出 0'
{
  printf '%s\n' 'import Fm40cWitnesses'
  sed -n 's/^theorem \([[:alnum:]_]*\).*$/#print axioms ChanTest.ForceSpecWitnesses.\1/p' Fm40cWitnesses.lean
} > Fm40cAxiomAudit.lean
lake env lean Fm40cAxiomAudit.lean > "$d/axioms.log"
if grep -q 'sorryAx' "$d/axioms.log"; then exit 1; fi
printf '%s\n' '见证与保序辅助引理均不依赖 sorryAx'
