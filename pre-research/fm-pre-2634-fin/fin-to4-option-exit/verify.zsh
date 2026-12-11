#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
mkdir -p logs
./replay.zsh all >logs/build.log 2>&1 || { cat logs/build.log >&2; exit 1; }
./replay.zsh read >logs/read.tsv
python3 independent.py logs/read.tsv | tee logs/independent.log
