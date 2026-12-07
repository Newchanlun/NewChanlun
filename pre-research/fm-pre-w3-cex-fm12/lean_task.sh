#!/usr/bin/env bash
set -eu
source "$(dirname "$0")/lean_env.sh"
lean "$ROOT/$1"

