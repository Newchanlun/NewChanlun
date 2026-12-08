#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
lean "$TASK/SecondChecks.lean" > "$TASK/第二实例.log" 2>&1

