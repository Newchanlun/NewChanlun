#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4 GIT_TERMINAL_PROMPT=0
export FM_SYSROOT FM_REAL_LEAN="$root/lean-runtime/bin/lean"
FM_SYSROOT=$(lean --print-prefix)
# 导入相邻脚本；Python 3.12 的 -I 会从 sys.path 去掉脚本目录。
exec python3 -I -c 'import runpy, sys; from pathlib import Path; f=Path(sys.argv[1]); sys.path.insert(0,str(f.parent)); runpy.run_path(str(f),run_name="__main__")' "$root/input/${1:-sample-build.py}"
