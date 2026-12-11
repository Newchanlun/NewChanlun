#!/bin/zsh
source "${0:A:h}/env.zsh"
mkdir -p build/project evidence
PIN=7d9b859143a00772453190818ad544f18107ab31
v=$("$LEAN_BIN" --version)
[[ "$v" == *'version 4.36.0,'* ]] || { print -u2 "需要 Lean 4.36.0；实际 $v"; exit 2; }
git -C "$REPO" cat-file -e "$PIN^{commit}"
python3 -B - "$REPO" "$PIN" "$PACKAGES" <<'PY'
import json, subprocess, sys
from pathlib import Path
repo,pin,cache=sys.argv[1:]
manifest=json.loads(subprocess.check_output(['git','-C',repo,'show',pin+':formal_math/lake-manifest.json']))
for pkg in manifest['packages']:
    dest=Path(cache)/pkg['name']
    got=subprocess.check_output(['git','-C',str(dest),'rev-parse','HEAD'],text=True).strip()
    if got!=pkg['rev']:
        sys.exit(f"缓存版本不符：{dest}，期望 {pkg['rev']}，实际 {got}")
PY
printf "%s\n" "$v" "固定主干 $PIN" "Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842" > evidence/environment.txt
python3 -B project-deps.py "$REPO" --build > evidence/project-build.log
go() { "$LEAN_BIN" -j1 -DwarningAsError=true "$@"; }
for m in Decision Normalize Fractals NativeChain Edges PenCertificate Handoff Windows FractalWindow; do
  go -o "build/$m.olean" "$m.lean"
done
go -o build/Cases.olean Cases.lean > evidence/cases.log
go -o build/Selected.olean Selected.lean > evidence/selected.log
go Audit.lean > evidence/axioms.log
go --run Tool.lean issue up old examples/reference.tsv > evidence/receipt.tsv
go --run Tool.lean check up old examples/inverted.tsv evidence/receipt.tsv > evidence/accepted.tsv
rc=0; go --run Tool.lean check up old examples/tie-broken.tsv evidence/receipt.tsv > evidence/rejected.log 2>&1 || rc=$?
[[ $rc == 2 ]] || { print -u2 "预期拒收状态 2，实际 $rc"; exit 1; }
print -r -- "拒收退出状态 $rc" >> evidence/rejected.log
go --run Tool.lean issue-fractals up examples/reference.tsv > evidence/fractals-receipt.tsv
go --run Tool.lean check-fractals up examples/inverted.tsv evidence/fractals-receipt.tsv > evidence/fractals.tsv
cat evidence/accepted.tsv evidence/rejected.log evidence/selected.log
