#!/bin/bash
# Run in the designated research directory; shared caches are read-only.
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
shared=/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/work_NEW4
diff -qr NEW4/Chan/Defs "$shared/Chan/Defs"
mkdir -p private-lib/ChanExplore
export TMPDIR="$root"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export LEAN_PATH="$root/private-lib:$shared/.lake/build/lib/lean"
for p in "$shared"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
witnesses() {
  (cd NEW4 && "$bin" -o ../private-lib/ChanExplore/Oracle.olean ChanExplore/Oracle.lean &&
    "$bin" ChanExplore/Witnesses.lean) > witnesses.log 2>&1
}
if [[ ${1:-all} == witnesses ]]; then witnesses; cat witnesses.log; exit; fi
(
cd NEW4
"$bin" -o ../private-lib/ChanExplore/Greedy.olean ChanExplore/Greedy.lean
"$bin" ChanExplore/Rules.lean
) >build.log 2>&1
witnesses
clang++ -O3 -std=c++17 NEW4/ChanExplore/enumerate.cpp -o enum
./enum 4 10 >zig4.log
./enum -1 9 >upper.log
./enum 5 10 >zig5.log
clang++ -O2 -std=c++17 NEW4/ChanExplore/oracle.cpp -o oracle-gen
./oracle-gen
(cd NEW4 && "$bin" --run ChanExplore/Oracle.lean ../cases.txt ../expected.txt) >oracle.log
clang++ -O3 -std=c++17 NEW4/ChanExplore/depth1.cpp -o depth1
./depth1 >depth1.log
orig=/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4
(cd "$orig" && find Chan/Defs -type f -exec shasum -a 256 {} + | LC_ALL=C sort -k2) > defs-original.sha256
(cd NEW4 && find Chan/Defs -type f -exec shasum -a 256 {} + | LC_ALL=C sort -k2) > defs-copy.sha256
diff -u defs-original.sha256 defs-copy.sha256 > defs-diff.log
cat build.log oracle.log
wc -l defs-{original,copy}.sha256
du -sh .


