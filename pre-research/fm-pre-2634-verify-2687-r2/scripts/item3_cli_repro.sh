#!/usr/bin/env bash
set -euo pipefail
REPO=/var/tmp/fm-pre-2634-verify-2687-r2/repo
OUT=/var/tmp/fm-pre-2634-verify-2687-r2/out-item3-cli
rm -rf "$OUT"
mkdir -p "$OUT"

cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4

# Repro 1: Pure Lean 4 core dependent arrow binder (i : Fin 2) -> ...
cat > "$OUT/bypass_fin_pi.json" <<'EOF'
[
  {"id":"BypassFinPiMemo+0","lean":"fun xs i => decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassFinPiMemo+0","universe":0,"memo":true,"note":"纯核心语法依赖箭头绑定 Fin 2 类型的 i，并声明 memo。"},
  {"id":"BypassFinPiPlain+0","lean":"fun xs i => decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassFinPiPlain+0","universe":0,"memo":false,"note":"同一命题，不声明 memo。"}
]
EOF

python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local "$OUT/bypass_fin_pi.json" \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out "$OUT/mine_fin_pi_7"

# Repro 2: letI binder rebinding i
cat > "$OUT/bypass_leti.json" <<'EOF'
[
  {"id":"BypassLetIMemo+0","lean":"fun xs i => decide (letI i : Nat := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassLetIMemo+0","universe":0,"memo":true,"note":"用 letI 重绑定 i，并声明 memo。"},
  {"id":"BypassLetIPlain+0","lean":"fun xs i => decide (letI i : Nat := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)","span":[0,6],"backed_by":"","dual":"BypassLetIPlain+0","universe":0,"memo":false,"note":"同一命题，不声明 memo。"}
]
EOF

python3 -I formal_lab/tools/sm.py mine \
  --len 7..7 \
  --local "$OUT/bypass_leti.json" \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out "$OUT/mine_leti_7"

# Analyze both CLI outputs
python3 - <<'PY'
from pathlib import Path

def check_two_col(tsv_path, label):
    total = diff = 0
    first = None
    with Path(tsv_path).open(encoding="utf-8") as f:
        header = f.readline().strip()
        for line in f:
            n_s, key_s, masks_s = line.rstrip("\n").split("\t")
            n = int(n_s)
            for i, m in enumerate(map(int, masks_s.split())):
                if i + 6 <= n:
                    total += 1
                    col0 = bool(m & 2)  # memo=true
                    col1 = bool(m & 1)  # memo=false
                    if col0 != col1:
                        diff += 1
                        if first is None:
                            first = (n, key_s, i, col0, col1)
    print(f"CLI_{label}: total={total} diff={diff} first={first}")

check_two_col("/var/tmp/fm-pre-2634-verify-2687-r2/out-item3-cli/mine_fin_pi_7/objects.tsv", "FIN_PI_7")
check_two_col("/var/tmp/fm-pre-2634-verify-2687-r2/out-item3-cli/mine_leti_7/objects.tsv", "LETI_7")
PY

# Direct Lean #eval verification of ground-truth on the first 7-seg witnesses
cat > "$OUT/check_witness.lean" <<'EOF'
import ChanLabTools.SmallModel
import ChanLab.Proved.Tower.RowInvariance

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level ChanLabTools.SmallModel

def xsFin7 : Segs := Chan.Proofs.CanonicalTower.prices [0, 3, 2, 3, 0, 1, 0, 1]
def xsLet7 : Segs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 1, 0, 3, 2, 3]

#eval ("fin_pi_direct_i0", decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xsFin7.drop i).take 5) [] 0).head?.isSome = true))
#eval ("fin_pi_outer_i0", decide ((ChanLab.Tower.walkRow noCapRule 0 ((xsFin7.drop 0).take 5) [] 0).head?.isSome = true))
#eval ("fin_pi_outer_i1", decide ((ChanLab.Tower.walkRow noCapRule 0 ((xsFin7.drop 1).take 5) [] 0).head?.isSome = true))
#eval ("letI_direct_i0", decide (letI i : Nat := 0 + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xsLet7.drop i).take 5) [] 0).head?.isSome = true))
#eval ("letI_outer_i0", decide ((ChanLab.Tower.walkRow noCapRule 0 ((xsLet7.drop 0).take 5) [] 0).head?.isSome = true))
EOF

(cd formal_lab && lake env lean "$OUT/check_witness.lean")
