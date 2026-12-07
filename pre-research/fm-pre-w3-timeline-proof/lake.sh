#!/bin/bash
set -eo pipefail
export PATH="$HOME/.elan/bin:$PATH"
REPO="/home/silencehan/fm-tmp/fm-pre-w3-timeline-proof/repo"
export FM_TMPDIR="/home/silencehan/fm-tmp/fm-pre-w3-timeline-proof/tmp"
mkdir -p "$FM_TMPDIR"
cd "$REPO"
source scripts/fm_env.sh
cd formal_math
findmnt -n -o OPTIONS -M "$PWD/.lake/packages" | grep -qw ro
exec lake "$@"
