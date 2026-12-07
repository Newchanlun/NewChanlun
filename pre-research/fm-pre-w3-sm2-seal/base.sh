#!/bin/bash
set -euo pipefail
gh api repos/Newchanlun/NewChanlun/tarball/7171ee197302ab0a101903ffd29b2ff4ec73a53e | tar -xz --strip-components 1 --include '*/formal_math/*' --include '*/scripts/fm_env.sh' --include '*/docs/chanlun/text/blog/108-第108课.md' -f -

