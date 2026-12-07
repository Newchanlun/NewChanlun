#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/checkout"
h=708071162e10256d67ff8e477557bfba8732d4f2
b=5231e791b9d0a748838fde20c330745b259206b4
a=f192d08f45fc00d69d4cbb04eac1d1c298883cb1
f=967a8fb10d663bb0e68eca163f6e6724e2599205
o=beca2bbd4b39f744ce1a535136cd449c97fa8a3f
git log -1 --format='%H %P %T' "$h"
git merge-base "$h" "$b"
git diff "$b" "$h" | git patch-id --stable
git diff --name-only "$b" "$h"
git diff --exit-code "$b" "$h" -- formal_math/statement-lock.json
git log --oneline "$o..$b"
git diff --name-only "$o" "$b"
git diff "$a" "$f"
t=$(git merge-tree --write-tree "$f" "$b")
echo "重建树 $t"
test "$t" = "$(git rev-parse "$h^{tree}")"
