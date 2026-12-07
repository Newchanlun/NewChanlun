#!/bin/bash
set -e
for m in "$@"; do
  orb bash lake.sh env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean" >"$m.log" 2>&1 || { cat "$m.log"; exit 1; }
done
