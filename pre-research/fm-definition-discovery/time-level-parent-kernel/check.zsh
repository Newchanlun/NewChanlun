#!/bin/zsh
set -euo pipefail
: ${REPO:=$(git rev-parse --show-toplevel)}
R=${REPO:A}
D=${0:A:h}
cd "$D"
: ${CACHE:=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src}
: ${PACKAGES:=$CACHE/formal_math/.lake/packages}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
if (( ! ${+FROZEN_CACHE} )); then
  FROZEN_CACHE=/Volumes/AgentStorage/fm-2753-r2/independent-parent-recursion.eIYD1n
  [[ -d "$FROZEN_CACHE" ]] || FROZEN_CACHE=''
fi
base=780360ced79df81aecdfca1b44531d6c8cb9c4ce
pin=08297d87992ade4cf61266aca3ab855e8622b3a4
math=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
src=pre-research/fm-definition-discovery/time-level-parent-recursion
v=$("$LEAN_BIN" --version)
[[ "$v" == *'version 4.36.0,'* ]]
[[ "$(git -C "$PACKAGES/mathlib" rev-parse HEAD)" == "$math" ]]
print -ru2 -- "$v"
tmp=$(mktemp -d "$PWD/.check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
python3 -B - "$R" "$CACHE" "$base" <<'PY'
from pathlib import Path
import re,subprocess,sys
repo,cache,pin=sys.argv[1:]
seen=set()
def visit(n):
    if n in seen: return
    seen.add(n)
    pkg='formal_lab' if n.startswith('ChanLab.') else 'formal_math'
    rel=Path(*n.split('.')).with_suffix('.lean')
    code=subprocess.check_output(['git','-C',repo,'show',f'{pin}:{pkg}/{rel}'])
    root=Path(cache)/pkg
    if (root/rel).read_bytes()!=code or not (root/'.lake/build/lib/lean'/rel.with_suffix('.olean')).is_file(): raise SystemExit(f'原生缓存不匹配：{n}')
    for sub in re.findall(r'^(?:(?:public|private|meta|all) )*import (?:all )?(Chan(?:Lab)?\.[\w.]+)',code.decode(),re.M): visit(sub)
for n in ['ChanLab.Proved.Tower.RuleComparison','ChanLab.Proved.Tower.Prefix','Chan.Proofs.CenterBasics','Chan.Proofs.InterfaceLaws','Chan.Proofs.CanonicalTowerExistence']: visit(n)
print(f'原生 {pin}：{len(seen)} 个源码模块与缓存匹配',file=sys.stderr)
PY
old=(frozen/Quotient frozen/Cross frozen/Residual Native Geometry Stair Tiles)
ps=("$tmp" "$CACHE"/formal_{lab,math}/.lake/build/lib/lean "$PACKAGES"/*/.lake/build/lib/lean(N))
flags=(-j1 -DwarningAsError=true)
if [[ -n "$FROZEN_CACHE" ]]; then
  for f in $old; do
    git -C "$R" show "$pin:$src/$f.lean" | cmp -s - "$FROZEN_CACHE/frozen-src/$f.lean"
    [[ -s "$FROZEN_CACHE/build/${f:t}.olean" ]]
  done
  ps=("$tmp" "$FROZEN_CACHE/build" "${ps[@]:1}")
  export LEAN_PATH="${(j.:.)ps}"
else
  export LEAN_PATH="${(j.:.)ps}"
  for f in $old; do
    git -C "$R" show "$pin:$src/$f.lean" > "$tmp/${f:t}.lean"
    "$LEAN_BIN" $flags -R "$tmp" -o "$tmp/${f:t}.olean" "$tmp/${f:t}.lean" > "$tmp/${f:t}.log" || { cat "$tmp/${f:t}.log" >&2; exit 1; }
  done
fi
if (( $# )); then
  [[ $# == 2 && "$1" == --quotes ]] || { print -u2 '用法：check.zsh [--quotes M]'; exit 2; }
  "$LEAN_BIN" $flags --run Emit.lean "$2"
else
  print -ru2 -- "已审依赖 $pin"
  for f in Path Layout Motifs Family Prices Cuts Bridge Receipts Tower; do
    "$LEAN_BIN" $flags -o "$tmp/$f.olean" "$f.lean"
  done
fi
