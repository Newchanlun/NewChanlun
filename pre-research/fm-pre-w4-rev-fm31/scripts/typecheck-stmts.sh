#!/bin/bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31
cp "$d/Fm31Stmts.lean" Fm31Stmts.lean
lean -o .lake/build/lib/lean/Fm31Stmts.olean Fm31Stmts.lean
