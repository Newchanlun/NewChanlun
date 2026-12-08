#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-audit-verify-fm85/repo"
LOGDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-verify-fm85/logs"
SCRATCH="/var/tmp/fm-pre-w4-audit-verify-fm85/check_legality.lean"

cd "$REPO"
# shellcheck disable=SC1091
source "$REPO/scripts/fm_env.sh"

cd "$REPO/formal_math"
cat > "$SCRATCH" <<'EOF'
import Chan.Audit.Cases.Fm85AuthorCases
import Chan.Defs.Alt.Zigzag
open Chan.Audit.Cases.Fm85AuthorCases Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center

example : segs026.IsChain (fun a b => a.dir ≠ b.dir) := by decide
example : segs026Strict.IsChain (fun a b => a.dir ≠ b.dir) := by decide
example : segs043.IsChain (fun a b => a.dir ≠ b.dir) := by decide

def alt026 : AltSeq Nat := ⟨segs026, by decide⟩
def alt026Strict : AltSeq Nat := ⟨segs026Strict, by decide⟩
def alt043 : AltSeq Nat := ⟨segs043, by decide⟩

def zig026 : Zigzag Nat := ⟨alt026, by decide⟩
def zig026Strict : Zigzag Nat := ⟨alt026Strict, by decide⟩
def zig043 : Zigzag Nat := ⟨alt043, by decide⟩

example : IsInclusionFree (klineNormalize ⟨.up⟩ (bars031WithHigh 538650 (by decide))) := by decide
example : IsInclusionFree (klineNormalize ⟨.up⟩ (bars031WithHigh 538660 (by decide))) := by decide

example :
    (Center.window? segs026 0 5).map (fun z => z.departureIndex? .down segs026) = some (some 4) ∧
    (Center.window? segs026 1 5).map (fun z => z.departureIndex? .down segs026) = some (some 4) := by decide +kernel

example :
    (Center.window? segs026Strict 0 3).map (fun z => z.departureIndex? .down segs026Strict) = some none ∧
    (Center.window? segs026Strict 1 4).isNone = true ∧
    (Center.window? segs026Strict 0 4).isNone = true := by decide +kernel
EOF

lake env lean "$SCRATCH" 2>&1 | tee "$LOGDIR/check-legality.log"
echo "LEGALITY_CHECK_OK"
