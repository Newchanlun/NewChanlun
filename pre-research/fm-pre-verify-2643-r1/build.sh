#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2643-r1/repo/formal_math
git diff --name-only f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d HEAD | sed 's|^formal_math/||;s|/|.|g;s|.lean$||' > ../../modules
mkdir -p .lake
cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 .lake/packages
p=$PWD/.lake/packages
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
find "$p" -type l -printf '%p -> %l\n' > ../../links
while read -r link arrow to; do case "$(realpath "$link")" in "$p"/*) ;; *) exit 1 ;; esac; done < ../../links
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
mapfile -t mods < ../../modules
lean --version
python3 - <<'PY' > ../../libmods
from pathlib import Path
import re
seen=set();ext=set()
def visit(mod):
 if mod in seen:return
 seen.add(mod);p=Path(mod.replace('.','/')+'.lean')
 if not p.exists():
  if mod.startswith(('Mathlib.','Batteries.','Qq.','Aesop.')):ext.add(mod)
  return
 for m in re.findall(r'^(?:(?:public|meta|private) +)*import +([\w.]+)',p.read_text(),re.M):visit(m)
for m in Path('../../modules').read_text().splitlines():visit(m)
print('\n'.join(sorted(ext)))
PY
mapfile -t lib < ../../libmods
lake --no-build build "${lib[@]}"
lake build --wfail "${mods[@]}"

