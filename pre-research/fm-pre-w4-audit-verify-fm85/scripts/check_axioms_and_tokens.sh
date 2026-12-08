#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-audit-verify-fm85/repo"
LOGDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-verify-fm85/logs"
SCRATCH="/var/tmp/fm-pre-w4-audit-verify-fm85/check_axioms.lean"

cd "$REPO"
# shellcheck disable=SC1091
source "$REPO/scripts/fm_env.sh"

cat > "$SCRATCH" <<'EOF'
import Chan.Audit.Cases.Fm85AuthorCases

#print axioms Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch
#print axioms Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3
#print axioms Chan.Audit.Cases.Fm85AuthorCases.case026_as6_geometry_yes_formal_no
#print axioms Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows
#print axioms Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top
#print axioms Chan.Audit.Cases.Fm85AuthorCases.case043_as5_both_orientations_seed
EOF

cd "$REPO/formal_math"
echo "=== #print axioms ===" | tee "$LOGDIR/axioms-and-tokens.log"
lake env lean "$SCRATCH" 2>&1 | tee -a "$LOGDIR/axioms-and-tokens.log"

echo "" | tee -a "$LOGDIR/axioms-and-tokens.log"
echo "=== Forbidden token scan ===" | tee -a "$LOGDIR/axioms-and-tokens.log"
python3 - <<'PY' 2>&1 | tee -a "$LOGDIR/axioms-and-tokens.log"
import re
from pathlib import Path
src = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/repo/formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean").read_text(encoding="utf-8")
tokens = [
    "sorry", "admit", "native_decide", "axiom", "unsafe",
    "implemented_by", "extern", "partial", "#eval", "set_option",
    "maxRecDepth", "maxHeartbeats", "include_str", "run_tac", "run_cmd", "by_elab"
]
hits = []
for i, line in enumerate(src.splitlines(), 1):
    for t in tokens:
        if re.search(rf"(?<![A-Za-z0-9_]){re.escape(t)}(?![A-Za-z0-9_])", line):
            hits.append((i, t, line))
if not hits:
    print("FORBIDDEN_TOKENS: NONE")
else:
    for h in hits:
        print("HIT:", h)
PY
