#!/usr/bin/env bash
set -euo pipefail
base=Newchanlun-NewChanlun-e9407b8
tar -xzf src.tar.gz -C build --strip-components=1 "$base/formal_math" "$base/scripts/fm_env.sh" "$base/docs/chanlun/text/blog/091-第91课.md"
