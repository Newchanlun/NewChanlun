#!/bin/zsh
set -euo pipefail
: ${REPO:=$(git rev-parse --show-toplevel)}
R=${REPO:A}
cd "${0:A:h}"
: ${CACHE:=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src}
: ${PACKAGES:=$CACHE/formal_math/.lake/packages}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
version=$("$LEAN_BIN" --version)
[[ "$version" == *'version 4.36.0,'* ]]
print -r -- "$version"
[[ "$(git -C "$PACKAGES/mathlib" rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
python3 -B - "$R" "$CACHE" <<'PY'
from pathlib import Path
import re,subprocess,sys
repo,cache=sys.argv[1:]
pin='780360ced79df81aecdfca1b44531d6c8cb9c4ce'
seen=set()
def visit(name):
    if name in seen: return
    seen.add(name)
    rel=Path(*name.split('.')).with_suffix('.lean')
    pkg='formal_lab' if name.startswith('ChanLab.') else 'formal_math'
    root=Path(cache)/pkg
    code=subprocess.check_output(['git','-C',repo,'show',f'{pin}:{pkg}/{rel}'])
    if (root/rel).read_bytes()!=code or not (root/'.lake/build/lib/lean'/rel.with_suffix('.olean')).is_file():
        raise SystemExit(f'缓存和指定源码不一致：{name}')
    for n in re.findall(r'^(?:(?:public|private|meta|all) )*import (?:all )?(Chan(?:Lab)?\.[\w.]+)',code.decode(),re.M): visit(n)
for top in ['ChanLab.Proved.Tower.StructuralStopLoss','ChanLab.Proved.Tower.MinConfirmDelay','Chan.Proofs.CarryNineBasics','ChanLab.Proved.Tower.RuleComparison','Chan.Proofs.InterfaceLaws','Chan.Proofs.CanonicalTowerExistence','Chan.Proofs.CenterBasics']: visit(top)
print('原生源码',pin,'匹配模块',len(seen),flush=True)
PY
tmp=$(mktemp -d "$PWD/.check.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp frozen/{Quotient,Cross}.lean "$tmp/"
ps=("$tmp" "$CACHE"/formal_{lab,math}/.lake/build/lib/lean "$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)ps}"
flags=(-j1 -DwarningAsError=true)
for f in Quotient Cross; do "$LEAN_BIN" $flags -R "$tmp" -o "$tmp/$f.olean" "$tmp/$f.lean" > "$tmp/$f.log" || { cat "$tmp/$f.log"; exit 1; }; done
for f in AfterBreak Budget Monitor Stream Edge; do
  "$LEAN_BIN" $flags -o "$tmp/$f.olean" "$f.lean"
done
"$LEAN_BIN" $flags Example.lean
