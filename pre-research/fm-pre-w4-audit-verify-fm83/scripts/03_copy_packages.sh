#!/usr/bin/env bash
set -euo pipefail

GOLD="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"
PACKAGES="${WORKDIR}/packages"
CHECKOUT="${WORKDIR}/repo"

rm -rf "${PACKAGES}" "${CHECKOUT}/formal_math/.lake/packages"
cp -a "${GOLD}" "${PACKAGES}"
mkdir -p "${CHECKOUT}/formal_math/.lake"
ln -s "${PACKAGES}" "${CHECKOUT}/formal_math/.lake/packages"

ENTRY="${CHECKOUT}/formal_math/.lake/packages"
test -d "${ENTRY}/mathlib"
test "$(realpath "${ENTRY}")" = "${PACKAGES}"
test "$(realpath "${ENTRY}/mathlib")" = "${PACKAGES}/mathlib"

echo "Packages ready at ${PACKAGES}"
df -h /var/tmp
