#!/bin/bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-audit-draft-fm85/baseline
python3 -I formal_math/sources/cases/fm60a/inventory/check.py
python3 -I formal_math/sources/cases/fm60a/market/check.py
python3 -I formal_math/sources/cases/fm60a/author-statements/check.py
python3 -I formal_math/verification/gate11/check_admit_identity.py
