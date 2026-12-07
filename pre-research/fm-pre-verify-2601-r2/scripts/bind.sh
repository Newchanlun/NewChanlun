#!/bin/bash
set -eu
cd "$(dirname "$0")/../src"
b=5a6ab76810cb223acaecc37c12d44b7bb241a74c
h=07bb4f3625bdc26ca203907bee1cf10d6601a79a
o=cf482eae3b411769f6e7de4813453fdbf59e94ec
a=6b19dd4d8bb432b02abfa7053a1b18d7db622b29
f=a46835fd1c32543edf413a8ffe22dc9d75278e71
git show -s --format='%H %P %T' "$h"
git merge-base "$b" "$h"
git rev-list --count "$o..$b"; git diff --name-only "$o" "$b"
git diff --numstat "$a" "$f"; git diff --numstat "$b" "$h"; git diff "$b" "$h" | git patch-id --stable
git merge-tree --write-tree "$f" "$b"; git rev-parse "$h^{tree}" "$f:formal_math" "$h:formal_math" "$b:formal_math" "$o:formal_math"
git diff --exit-code "$b" "$h" -- formal_math/statement-lock.json
