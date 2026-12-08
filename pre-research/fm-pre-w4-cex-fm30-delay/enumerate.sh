#!/bin/bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm30-delay
art=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay
cd "$task/repo/formal_math"
cp "$art/Enumerate.lean" .
exec bash "$art/run.sh" Enumerate.lean
