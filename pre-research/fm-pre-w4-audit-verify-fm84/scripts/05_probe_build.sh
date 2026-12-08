#!/usr/bin/env bash
set -euo pipefail

export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/bin:/bin"
unset LEAN_SYSROOT
cd /var/tmp/fm-pre-w4-audit-verify-fm84/repo/formal_math

# 确认 packages 指向独占副本而非金源
entry="$PWD/.lake/packages"
test "$(realpath "$entry")" = "/var/tmp/fm-pre-w4-audit-verify-fm84/packages"
test "$(realpath "$entry/mathlib")" = "/var/tmp/fm-pre-w4-audit-verify-fm84/packages/mathlib"

lean --version
lake --version

# 先 dry-run / 检查 build 计划，或用 --offline 禁止联网下载
lake build --offline --wfail Chan.Audit.Math.Fm84EmptyTower
