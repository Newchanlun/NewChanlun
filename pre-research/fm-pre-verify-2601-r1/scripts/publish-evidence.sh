#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
W="$PWD"; D="/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2601-r1"
test ! -e "$D"
mkdir -m 700 "$D"
cp -R 核验.md scripts logs records "$D/"
/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "$W"
