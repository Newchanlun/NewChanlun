#!/usr/bin/env bash
set -eu
for mod in Relation Guard; do
  cp "../../$mod.lean" "$mod.lean"
  lean -o ".lake/build/lib/lean/$mod.olean" "$mod.lean"
done
lean ../../Kernel.lean
lean ../../Replacements.lean
