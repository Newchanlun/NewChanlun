#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
w=$PWD
o=$w/orig
mkdir -p "$o"/{build,Research2555}
cp materials/fm-pre-2555-dir/Research2555/*.lean "$o/Research2555/"
cp materials/fm-pre-2555-audit/*.lean "$o/"
cp materials/fm-pre-2555-audit/inventory/baseline/*.lean "$o/build/"
export LEAN_PATH="$w/local-build:$o:$(printf '%s:' "$w"/packages/*/.lake/build/lib/lean)"
l=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
cd "$o"
for m in Research2555/{Defs,Cases,Structure,Reachability,Consistency} build/{BaselineReachability,BaselineReachableTrend} Probe Agreement Bounds More Mirror9 Domain Extra Joined JoinedFrame Seeded BridgeFrames Delegate Next; do
 echo "$m"
 "$l" -R . -o "$m.olean" "$m.lean" > "$w/logs/orig_${m##*/}.log" 2>&1 || { tail -10 "$w/logs/orig_${m##*/}.log"; exit 1; }
done
