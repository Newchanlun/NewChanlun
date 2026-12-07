#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
python3 - <<'PY'
from pathlib import Path
w=Path.cwd();f=w/'checkout/formal_math'
paths=[p.relative_to(f).with_suffix('') for p in sorted(f.rglob('*.lean')) if p.relative_to(f).parts[0] not in ('verification','sources')]
(w/'scripts/Probe.lean').write_text('module\nimport Lean\n'+''.join('import all '+'.'.join(p.parts)+'\n' for p in paths)+(w/'scripts/probe-body.txt').read_text())
PY
orb bash -c 'set -eu; v=/var/tmp/fm-pre-2296-seal-audit-volume; p="$v/gate/audited/.lake/build/lib/lean"; for i in "$v"/packages/*/.lake/build/lib/lean; do p="$p:$i";done; export LEAN_PATH="$p"; cd "$1"; "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" scripts/Probe.lean' _ "$PWD" >logs/kernel-scan.txt 2>&1
