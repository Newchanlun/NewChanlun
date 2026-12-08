#!/bin/bash
set -euo pipefail
cd formal_math
p=$PWD/.lake/packages
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
while IFS= read -r -d '' l; do case "$(realpath "$l")" in "$p"/*) ;; *) exit 1 ;; esac; done < <(find "$p" -type l -print0)
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
lean --version
set -- Chan.Audit.Separation.Fm83Windows Chan.Audit.Math.Fm83Return Chan.Audit.Math.Fm84B31 Chan.Audit.Cases.Fm85AuthorCases
python3 - "$@" <<'PY' > ../../imports
import re,sys,pathlib
seen=set(); external=set()
def visit(x):
 if x in seen:return
 seen.add(x)
 p=pathlib.Path(x.replace('.','/')+'.lean')
 if not p.is_file():
  if x.startswith(('Mathlib.','Batteries.','Qq.','Aesop.')):external.add(x)
  return
 for s in re.findall(r'^(?:(?:public|meta|private) +)*import +([\w.]+)',p.read_text(),re.M):visit(s)
for s in sys.argv[1:]:visit(s)
print('\n'.join(sorted(external)))
PY
test -s ../../imports
xargs -r lake --no-build build < ../../imports
lake build --wfail "$@"

