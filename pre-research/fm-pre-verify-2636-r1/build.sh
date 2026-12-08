#!/bin/bash
set -euo pipefail
e='/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2636-r1'
l='/var/tmp/fm-pre-verify-2636-r1'
cd "$l/repo"
python3 "$e/targets.py"
cd formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
p="$PWD/.lake/packages"
test "$(realpath "$p")" = "$l/repo/formal_math/.lake/packages"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
python3 - "$p" <<'PY'
import os,sys,pathlib
p=pathlib.Path(sys.argv[1])
for root,dirs,files in os.walk(p):
 for name in dirs+files:
  q=pathlib.Path(root,name)
  if q.is_symlink(): assert q.resolve().is_relative_to(p),q
PY
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
lean --version
mapfile -t deps < "$l/external"
mapfile -t mods < "$l/targets"
lake build --no-build --wfail "${deps[@]}"
lake build --wfail "${mods[@]}"
lake env lean "$l/Axioms.lean" > "$e/axioms.log"

