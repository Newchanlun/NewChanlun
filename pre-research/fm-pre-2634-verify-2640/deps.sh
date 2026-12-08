#!/bin/bash
set -e -o pipefail
root=/var/tmp/fm-pre-2634-verify-2640
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
p="$root/repo/formal_math/.lake/packages"
mkdir -p "$root/repo/formal_math/.lake"
test ! -e "$p"
cp -a "$gold" "$p"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
python3 - "$p" <<'PY'
from pathlib import Path
import os,sys
p=Path(sys.argv[1])
for base,ds,fs in os.walk(p):
    for name in ds+fs:
        q=Path(base)/name
        if q.is_symlink() and not q.resolve().is_relative_to(p): raise ValueError(q)
PY
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
realpath "$p" "$p/mathlib"
