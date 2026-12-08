#!/usr/bin/env bash
set -euo pipefail

GOLD="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
CHECKOUT="/var/tmp/fm-pre-w4-audit-verify-fm82/repo"
PKG_ROOT="/tmp/fm-pre-w4-audit-verify-fm82"
PACKAGES="${PKG_ROOT}/packages"

rm -rf "${PKG_ROOT}"
mkdir -p "${PKG_ROOT}"
cp -a "${GOLD}" "${PACKAGES}"

mkdir -p "${CHECKOUT}/formal_math/.lake"
rm -rf "${CHECKOUT}/formal_math/.lake/packages"
ln -s "${PACKAGES}" "${CHECKOUT}/formal_math/.lake/packages"

entry="${CHECKOUT}/formal_math/.lake/packages"
test -d "${entry}/mathlib"
test "$(realpath "${entry}")" = "${PACKAGES}"
test "$(realpath "${entry}/mathlib")" = "${PACKAGES}/mathlib"

echo "REALPATH_OK: $(realpath "${entry}")"
df -h /tmp /var/tmp
