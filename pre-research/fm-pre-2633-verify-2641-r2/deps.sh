#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-2633-verify-2641-r2
cd "$root/repo"
df -h "$root"
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
p="$PWD/formal_math/.lake/packages"
mkdir -p "$PWD/formal_math/.lake"
test ! -e "$p"
cp -a "$gold" "$p"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
python3 -I - "$p" <<'PY'
import os, sys
from pathlib import Path
p = Path(sys.argv[1])
for root, dirs, files in os.walk(p):
    for name in dirs + files:
        path = Path(root, name)
        if path.is_symlink() and not path.resolve().is_relative_to(p):
            sys.exit("副本有指向外部的链接：" + str(path))
print("独占副本：", p)
PY
test -e "$p/mathlib/.lake/build/lib/lean/Mathlib/Init.olean"
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
realpath "$p/mathlib"
df -h "$root"
