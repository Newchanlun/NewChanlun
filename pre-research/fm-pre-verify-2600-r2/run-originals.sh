#!/bin/bash
set -eu
for f in refs-src/*.lean; do
  name=$(basename "$f" .lean)
  bash original-check.sh -R refs-src -o "/refs/$name.olean" "$f"
done
bash original-check.sh OriginalCompare.lean

