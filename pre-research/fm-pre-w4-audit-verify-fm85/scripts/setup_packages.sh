#!/usr/bin/env bash
set -euo pipefail
GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
BASE="/var/tmp/fm-pre-w4-audit-verify-fm85"
PACKAGES="$BASE/packages"
CHECKOUT="$BASE/repo"

rm -rf "$PACKAGES"
cp -a "$GOLD" "$PACKAGES"

mkdir -p "$CHECKOUT/formal_math/.lake"
rm -rf "$CHECKOUT/formal_math/.lake/packages"
ln -s "$PACKAGES" "$CHECKOUT/formal_math/.lake/packages"

ENTRY="$CHECKOUT/formal_math/.lake/packages"
test -d "$ENTRY/mathlib"
test "$(realpath "$ENTRY")" = "$PACKAGES"
test "$(realpath "$ENTRY/mathlib")" = "$PACKAGES/mathlib"

mkdir -p "$CHECKOUT/formal_math/Chan/Audit/Cases"
cp "$BASE/draft/Fm85AuthorCases.lean" "$CHECKOUT/formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean"
sha256sum "$CHECKOUT/formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean"
echo "SETUP_PACKAGES_OK"
