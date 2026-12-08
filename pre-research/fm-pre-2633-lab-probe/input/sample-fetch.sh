#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
source=900487ace94e0f0eb3486660da73c1df6eb0a144
prefix=pre-research/fm-pre-2493-units
cd "$root/repo"
exec > "$root/logs/sample-fetch.log" 2>&1
export GIT_TERMINAL_PROMPT=0
git rev-parse "$source"
git ls-tree -r --name-only "$source" "$prefix"
mkdir -p "$root/sample"
git archive "$source" "$prefix/Explore" "$prefix/AuditAxioms.lean" "$prefix/REPORT.md" | tar -x -C "$root/sample"
