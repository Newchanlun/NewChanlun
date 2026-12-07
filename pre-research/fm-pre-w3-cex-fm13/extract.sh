#!/bin/bash
set -eu
tar -xzf src.tar.gz -C build --strip-components=1 Newchanlun-NewChanlun-e9407b8/formal_math Newchanlun-NewChanlun-e9407b8/scripts/fm_env.sh
mkdir -p build/formal_math/.lake/build/lib/lean/Chan/Defs/Path
ln -s /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 build/formal_math/.lake/packages
orb realpath build/formal_math/.lake/packages/mathlib
orb bash lean-orb.sh --version
orb bash lean-orb.sh -o .lake/build/lib/lean/Chan/Defs/Path/History.olean Chan/Defs/Path/History.lean
orb bash lean-orb.sh ../../Fm13Stmts.lean > signatures.log
