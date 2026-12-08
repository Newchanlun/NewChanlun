#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2643-r2/repo/formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
p=$PWD/.lake/packages
mkdir -p "$p"
sudo -n mount --bind "$gold" "$p"
sudo -n mount -o remount,ro,bind "$p"
findmnt -n -M "$p" -o OPTIONS | grep -w ro
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
lean --version
python3 - <<'PY' > ../../externals
from pathlib import Path
import re
seen=set();ext=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 p=Path(m.replace('.','/')+'.lean')
 if not p.exists():
  if not m.startswith(('Lean','Init','Std')):ext.add(m)
  return
 for n in re.findall(r'^(?:(?:public|meta|private) +)*import +([\w.]+)',p.read_text(),re.M):visit(n)
visit('Chan.Proofs.ProxyKernelMacd')
print('\n'.join(sorted(ext)))
PY
mapfile -t deps < ../../externals
lake --no-build build "${deps[@]}"
lake build --wfail Chan.Proofs.ProxyKernelMacd
