#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm81"
REPO="$WORKDIR/repo"
FM="$REPO/formal_math"
PKGS="$FM/.lake/packages"

cd "$FM"

# 1. 核对独占依赖路径
test -d "$PKGS/mathlib"
test "$(realpath "$PKGS")" = "$PKGS"
test "$(realpath "$PKGS/mathlib")" = "$PKGS/mathlib"

# 2. 按 scripts/fm_env.sh 找工具链
source "$REPO/scripts/fm_env.sh"
which lean lake
lean --version
lake --version

# 3. 违禁词与局部 set_option 扫描
echo "=== FORBIDDEN TOKEN & SET_OPTION SCAN ==="
FILES=(
  "Chan/Audit/Math/SegmentBoundaryRefutation.lean"
  "Chan/Audit/Math/PrecisionRefutation.lean"
  "Chan/Audit/Separation/PenRuleSeparation.lean"
  "Chan/Audit/Separation/SegmentRuleSeparation.lean"
  "Chan/Audit/Cases/SegmentStandardizationCase.lean"
)
for f in "${FILES[@]}"; do
  echo "--- $f ---"
  grep -nE '\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial)\b|#eval|set_option' "$f" || echo "(clean)"
done

# 4. 逐模块 lake build --wfail（带防编译 Mathlib 看门狗）
MODULES=(
  "Chan.Audit.Math.SegmentBoundaryRefutation"
  "Chan.Audit.Math.PrecisionRefutation"
  "Chan.Audit.Separation.PenRuleSeparation"
  "Chan.Audit.Separation.SegmentRuleSeparation"
  "Chan.Audit.Cases.SegmentStandardizationCase"
)

# 也顺便核验起草报告引用的基线已有模块能否编译
BASE_MODULES=(
  "Chan.Audit.Math.LiteralRefutations"
  "Chan.Audit.Math.MainlinePenRefutations"
)

run_guarded_build() {
  local mod="$1"
  echo "=== lake build --wfail $mod ==="
  python3 -u - "$mod" <<'PYEOF'
import subprocess, sys, re
mod = sys.argv[1]
proc = subprocess.Popen(
    ["lake", "build", "--wfail", mod],
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1
)
forbidden = re.compile(r"Building (Mathlib|Batteries|Aesop|Qq|Plausible|ProofWidgets|ImportGraph|LeanSearchClient)\b")
for line in proc.stdout:
    sys.stdout.write(line)
    sys.stdout.flush()
    if forbidden.search(line):
        sys.stderr.write(f"ABORT: detected external package rebuild: {line}\n")
        proc.kill()
        sys.exit(99)
rc = proc.wait()
sys.exit(rc)
PYEOF
}

for m in "${MODULES[@]}" "${BASE_MODULES[@]}"; do
  run_guarded_build "$m"
done

echo "ALL BUILDS SUCCEEDED."
