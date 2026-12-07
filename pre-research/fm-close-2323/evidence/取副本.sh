#!/bin/sh
set -eu
D=$(cd "$(dirname "$0")/.." && pwd)
R=${1:-/Users/silencehan/Projects/NewChanlun}
mkdir -p "$D/work/r8"
git -C "$R" archive 55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df formal_math docs/agents/doctrine-rules.md docs/chanlun/text/blog | tar xf - -C "$D/work"
git -C "$R" archive af2362c01ea618b004fc177a7395c225f821e844 formal_math/formalization.yaml formal_math/HISTORY.md formal_math/Chan/Audit/Literal | tar xf - -C "$D/work/r8"
