#!/usr/bin/env bash
set -euo pipefail

source /var/tmp/fm-pre-w4-draft-fm24/repo/scripts/fm_env.sh
cd /var/tmp/fm-pre-w4-draft-fm24/repo/formal_math
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$1"
