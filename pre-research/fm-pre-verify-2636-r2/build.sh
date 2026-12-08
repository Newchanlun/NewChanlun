#!/bin/bash
set -euo pipefail
root=/var/tmp/fm-pre-verify-2636-r2
cd "$root/repo/formal_math"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
p="$PWD/.lake/packages"
test "$(realpath "$p")" = "$root/repo/formal_math/.lake/packages"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
python3 - "$p" <<'PY'
from pathlib import Path
import sys, os
p=Path(sys.argv[1])
for root, ds, fs in os.walk(p):
 for s in ds+fs:
  path=Path(root,s)
  if path.is_symlink(): assert path.resolve().is_relative_to(p), path
PY
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
lean --version
mods=(Chan.Audit.Cases.SegmentStandardizationCase Chan.Audit.Separation.Fm80UpperScan Chan.Audit.Separation.Fm82SecondBuy)
python3 - "${mods[@]}" > "$root/imports" <<'PY'
from pathlib import Path
import sys,re
seen=set(); external=set()
def visit(m):
 if m in seen:return
 seen.add(m);p=Path(m.replace('.','/')+'.lean')
 if p.is_file():
  for x in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)',p.read_text(),re.M):visit(x)
 elif not m.startswith(('Init','Std','Lean')):external.add(m)
for m in sys.argv[1:]: visit(m)
print(*sorted(external),sep='\n')
PY
mapfile -t deps < "$root/imports"
lake build --no-build --wfail "${deps[@]}"
lake build --wfail "${mods[@]}"
