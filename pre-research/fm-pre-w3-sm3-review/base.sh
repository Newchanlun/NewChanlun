#!/bin/bash
set -euo pipefail
gh api repos/Newchanlun/NewChanlun/tarball/d57c5b1a75fd9c688ab190a99a02995319bc9077 | tar -xz --strip-components 1 --include '*/formal_math/*' --include '*/scripts/fm_env.sh' --include '*/docs/chanlun/text/blog/108-第108课.md' -f -
