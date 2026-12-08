#!/bin/bash
set -eu
source "$(dirname "$0")/env.sh"
lean "$TASK/PriceReadings.lean" > "$TASK/价格读数.log" 2>&1

