#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-audit-draft-fm85/baseline
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git checkout --detach FETCH_HEAD
git rev-parse HEAD
