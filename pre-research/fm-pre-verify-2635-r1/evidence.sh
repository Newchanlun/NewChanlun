#!/bin/bash
set -euo pipefail
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1
cd repo
b=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d
h=25f7bebb53895d491a4618eede89bb391db47676
b0=37cb70ab3d02c490e6c244e5d694de530c5bad6b
h0=9dcefb30090d8a74deb5080ed10b0608dbe068fe
git diff "$b" "$h" | git patch-id --stable
git diff "$b0" "$h0" | git patch-id --stable
cmp <(git diff --raw -z --no-renames --no-abbrev "$b" "$h") <(git diff --raw -z --no-renames --no-abbrev "$b0" "$h0")
git rev-parse "$b:formal_math/verification/runner/run.py" "$h:formal_math" "$h0:formal_math"
git diff --name-status "$b" "$h"
git diff --numstat "$b0" "$h0"
git diff --name-only "$b0" "$b"
git log --first-parent --format='%H %P %s' "$b0..$h"
sha256sum formal_math/Chan/Proxy/*.lean
git branch -r --list '*/proof/fm-w4*'
git ls-tree -r --name-only origin/pack/w4-fm40b
git ls-tree -r --name-only d395dc1a1beaafa2acd56bb5c6edc16a023a3963
git ls-tree -r --name-only 3467efa24f37c5776632586142e5e44d770cdb84 | grep -E 'fm-pre-w4.*(REPORT|Stmts|Witness)'
mkdir -p ../pack ../early
f=d395dc1a1beaafa2acd56bb5c6edc16a023a3963
git archive "$f" pack/w4-stmts | tar -xC ../pack
for c in 20 30 40a; do
 git show "3467efa24f37c5776632586142e5e44d770cdb84:pre-research/fm-pre-w4-cex-fm$c/REPORT.md" > "../early/FM$c.md"
done
git archive origin/pack/w4-fm40b | tar -xC ../early
cd ../pack/pack/w4-stmts
sha256sum -c SHA256SUMS
