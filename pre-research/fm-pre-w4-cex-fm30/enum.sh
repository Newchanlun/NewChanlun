#!/bin/bash
source "$(dirname "$0")/env.sh"
cp "$TASK/Enum30.lean" .
lean -o .lake/build/lib/lean/Enum30.olean Enum30.lean
