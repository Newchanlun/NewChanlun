#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-cex-fm50/repo/formal_math"
echo "=== Chan/Defs files ==="
find "$REPO/Chan/Defs" -type f | sort
echo "=== grep Topology / Dense / PiNat / Monitor / B37 / SubOsc in Chan/Defs ==="
grep -rnE "Topology|Dense|PiNat|Monitor|B37|SubOsc|oscillation|Oscillation|thirdAt|phaseAt" "$REPO/Chan/Defs" || true
echo "=== grep valid_tower_threefold ==="
grep -rn "valid_tower_threefold" "$REPO/Chan" || true
