set -eu
cd /var/tmp/fm-pre-w4-draft-fm40c
export FM_TMPDIR="$PWD/tmp"
source scripts/fm_env.sh
cd formal_math
cd "$(pwd -P)"
entry="$PWD/.lake/packages"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
while IFS= read -r link; do
  case "$(realpath -e "$link")" in "$entry"/*) ;; *) exit 1;; esac
done < <(find "$entry" -type l)
lake env python3 "$(dirname "$0")/build_local.py" Chan.Defs.Dynamics.Divergence Chan.Proofs.StructImpulseBasics ChanTest.StructImpulseWitnesses Chan.Proofs.InterfaceLaws
