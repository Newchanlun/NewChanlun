#!/bin/sh
set -eu
# 在私有临时目录中重建同一提交，不接触主检出或外部缓存的写侧。
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
repo=${1:-/Users/silencehan/Projects/NewChanlun}
base=c2b2586c5504c5f022fa0bc1ef8d35e4e87c0ca6
stage=$(mktemp -d "$here/.replay.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
mkdir "$stage/build"
git -C "$repo" archive --format=tar --output="$stage/tree.tar" "$base" formal_math
tar -xf "$stage/tree.tar" -C "$stage/build"
cp "$here"/inventory/runlean.py "$here"/*.lean "$stage/"
cp -R "$here/inventory/Research2555" "$stage/"
cp "$here"/inventory/baseline/*.lean "$stage/build/"
cd "$stage"
for file in Research2555/Defs Research2555/Cases Research2555/Structure Research2555/Reachability Research2555/Consistency build/BaselineReachability build/BaselineReachableTrend AllAxioms Agreement Probe Bounds Extra More Domain Mirror9 Delegate Seeded Joined JoinedFrame BridgeFrames Next; do
  python3 runlean.py --olean "$file.lean"
done
