#!/bin/bash
source "$(dirname "$0")/env.sh"
lean "$TASK/$1.lean"
