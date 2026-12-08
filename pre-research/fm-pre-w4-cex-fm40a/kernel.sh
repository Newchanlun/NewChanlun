#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
lean "$TASK/KernelChecks.lean" > "$TASK/内核.log" 2>&1

