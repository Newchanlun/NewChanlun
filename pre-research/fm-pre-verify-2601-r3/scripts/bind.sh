#!/bin/bash
set -euxo pipefail
cd "$(dirname "$0")/../src"
h=cbc1389c0e10a8dbdd83db8496fcce0832cbd76e
b=8773b265ef978d80e515e435d837102298d12fb2
f=b543c21afdb8c3710ed8135010182f8fa2bfa71c
o=07bb4f3625bdc26ca203907bee1cf10d6601a79a
p=5a6ab76810cb223acaecc37c12d44b7bb241a74c
git rev-list --parents -n1 "$h"
git rev-parse "$f^" "$h^{tree}" "$f:formal_math" "$h:formal_math"
git merge-tree --write-tree "$f" "$b"
git merge-base "$h" "$b"
git log --oneline "$p..$b"
git diff --numstat "$o" "$f"
git diff --numstat "$b" "$h"
git diff --name-only "$p" "$b"
git diff "$b" "$h" | git patch-id --stable
git diff "$p" "$o" | git patch-id --stable
git diff --exit-code "$b" "$h" -- formal_math/statement-lock.json
git diff "$p" "$b" -- .github
