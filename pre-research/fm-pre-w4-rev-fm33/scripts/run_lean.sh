#!/usr/bin/env bash
set -euo pipefail
FILE="$1"
source /var/tmp/fm-pre-w4-rev-fm33/repo/scripts/fm_env.sh
cd /var/tmp/fm-pre-w4-rev-fm33/repo/formal_math
exec lake env lean "$FILE"
