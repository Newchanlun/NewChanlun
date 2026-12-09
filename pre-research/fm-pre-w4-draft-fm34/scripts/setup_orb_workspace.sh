#!/usr/bin/env bash
set -euo pipefail
gh auth token | orb run bash /Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/scripts/orb_clone_inner.sh
