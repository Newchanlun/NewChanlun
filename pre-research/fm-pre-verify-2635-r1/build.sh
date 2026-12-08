#!/bin/bash
set -eo pipefail
cd repo/formal_math
export FM_TMPDIR=/var/tmp/fm-pre-verify-2635-r1/tmp
source ../scripts/fm_env.sh
mkdir -p .lake
p="$PWD/.lake/packages"
cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$p"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
find "$p" -type l -printf '%p -> %l\n'
find "$p" \( -type d -o -type f \) -exec chmod u+w {} +
export LEAN_NUM_THREADS=4
lake build --no-build --wfail Mathlib.Tactic.Linarith || true
lake build --wfail Chan.Proofs.CenterBasics Chan.Proofs.KlineBasics Chan.Proofs.ProxyKernel Chan.Proofs.StructImpulseBasics ChanTest.CenterBasicsWitnesses ChanTest.KlineBasicsWitnesses ChanTest.ProxyKernelWitnesses ChanTest.StructImpulseWitnesses
