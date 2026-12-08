#!/bin/bash
# 在 Orb 内运行：把冻结件放进本克隆（仅本地，不提交）的 ChanExplore/V2655/ 并改写导入
set -e
T=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1
R=/var/tmp/fm-pre-verify-2655-r1/repo/formal_math
D=$R/ChanExplore/V2655
mkdir -p $D
cp $T/v2655/Dump.lean $D/Dump.lean
cp $T/frozen/Fm21Frozen.lean $D/Fm21Frozen.lean
cp $T/frozen/Fm21Witnesses.lean $D/Fm21Witnesses.lean
cp $T/frozen/Fm31Frozen.lean $D/Fm31Frozen.lean
sed 's/^public import Fm31Stmts$/public import ChanExplore.V2655.Fm31Frozen/' $T/frozen/Fm31Witnesses.lean > $D/Fm31Witnesses.lean
cp $T/frozen/Fm40cFrozen.lean $D/Fm40cFrozen.lean
sed 's/^public import Fm40cStmts$/public import ChanExplore.V2655.Fm40cFrozen/' $T/frozen/Fm40cWitnesses.lean > $D/Fm40cWitnesses.lean
sed 's/^import Fm40cStmts$/import ChanExplore.V2655.Fm40cFrozen/' $T/frozen/Fm40cOnlineWitness.lean > $D/Fm40cOnlineWitness.lean
grep -n '^\(public \)\?import' $D/*.lean
cd /var/tmp/fm-pre-verify-2655-r1/repo && git status --short
