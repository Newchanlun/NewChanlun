#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"
if [ -d "${WORKDIR}" ]; then
  find "${WORKDIR}" -type d -exec chmod u+w {} +
  rm -rf "${WORKDIR}"
fi
test ! -e "${WORKDIR}"
echo "Cleaned ${WORKDIR}"
df -h /var/tmp
