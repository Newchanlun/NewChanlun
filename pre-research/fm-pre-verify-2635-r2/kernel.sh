#!/bin/bash
set -eo pipefail
cd /var/tmp/fm-pre-verify-2635-r2/repo/formal_math
export FM_TMPDIR=/var/tmp/fm-pre-verify-2635-r2/tmp
source ../scripts/fm_env.sh
python3 "$1" "${@:2}"
