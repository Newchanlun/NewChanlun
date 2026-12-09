#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-2634-rebind-2706/repo"
cd "$REPO"
git sparse-checkout set formal_math formal_lab scripts
git fetch origin pull/2706/head
git checkout 0982cd2b9fbba2175969222a6e086581dfef2d5e
git rev-parse HEAD
