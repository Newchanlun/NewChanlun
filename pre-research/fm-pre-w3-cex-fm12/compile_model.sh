#!/usr/bin/env bash
set -eu
source "$(dirname "$0")/lean_env.sh"
for m in FiniteBase MapModels; do
  lean -R "$ROOT" -o ".lake/build/lib/lean/$m.olean" "$ROOT/$m.lean"
done

