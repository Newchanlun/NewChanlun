#!/bin/bash
set -eu
cd formal_math/Chan/Audit
for f in */$1*.lean; do
  printf '\n%s\n' "$f"
  nl -ba "$f"
done
