#!/bin/bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-cex-fm30-delay
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
set -u
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
entry="$PWD/.lake/packages"
mkdir -p .lake
test ! -e "$entry"
test ! -L "$entry"
cp -a "$gold" "$entry"
bash /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay/cache-check.sh
