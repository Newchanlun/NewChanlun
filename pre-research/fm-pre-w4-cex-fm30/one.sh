#!/bin/bash
source "$(dirname "$0")/env.sh"
lean --run "$TASK/RunEnum.lean" "$1"
