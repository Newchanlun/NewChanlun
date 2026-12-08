#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
lean "$TASK/EdgeCases.lean" > "$TASK/边界.log" 2>&1

