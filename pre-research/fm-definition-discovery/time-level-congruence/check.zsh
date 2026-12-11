#!/bin/zsh
set -euo pipefail
: ${REPO:=$PWD}
R=${REPO:A}
cd "${0:A:h}"
: ${ROOT:=/Volumes/AgentStorage/fm-2753-r2/query-segment-center/verified/native}
: ${PACKAGES:=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
[[ "$("$LEAN_BIN" --version)" == *'version 4.36.0,'* ]]
[[ "$(git -C "$PACKAGES/mathlib" rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
# 原生缓存的导出源码须逐项等于本次主干固定版；不复制或改写缓存。
: ${NATIVE_SRC:=${ROOT:h}/src}
python3 -B - "$R" "$ROOT" "$NATIVE_SRC" <<'PY2'
from pathlib import Path
import re, subprocess, sys
repo, out, src = sys.argv[1:]
pin = '780360ced79df81aecdfca1b44531d6c8cb9c4ce'
seen = set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    rel = Path(*name.split('.')).with_suffix('.lean')
    pkg = 'formal_lab' if name.startswith('ChanLab.') else 'formal_math'
    code = subprocess.check_output(['git','-C',repo,'show',f'{pin}:{pkg}/{rel}'])
    if (Path(src)/rel).read_bytes() != code or not (Path(out)/rel.with_suffix('.olean')).is_file():
        raise SystemExit(f'原生缓存不匹配：{name}')
    for dep in re.findall(r'^(?:(?:public|private|meta|all) )*import (?:all )?(Chan(?:Lab)?\.[\w.]+)',code.decode(),re.M):
        visit(dep)
for top in ('ChanLab.Proved.Tower.Prefix','Chan.Proofs.InterfaceLaws','Chan.Proofs.CanonicalTowerExistence'):
    visit(top)
print(f'主干 {pin}；匹配的原生模块 {len(seen)} 个', flush=True)
PY2
tmp=$(mktemp -d "$PWD/.local-check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
git -C "$R" show ea1e115aa47068787775ab756ac4897abbe62ba6:pre-research/fm-definition-discovery/discovery-causal-objects/Quotient.lean > "$tmp/Quotient.lean"
ps=("$tmp" "$ROOT" "$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)ps}"
"$LEAN_BIN" -j1 -DwarningAsError=true -R "$tmp" -o "$tmp/Quotient.olean" "$tmp/Quotient.lean"
"$LEAN_BIN" -j1 -DwarningAsError=true Cross.lean
