#!/bin/bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31
cp "$d/scripts/exhaust.lean" ExhaustFM31.lean
lean --run ExhaustFM31.lean
