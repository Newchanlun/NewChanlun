#!/usr/bin/env bash
set -eu
root=Newchanlun-NewChanlun-e9407b8
tar -xzf src.tar.gz -C build --strip-components 1 "$root/formal_math" "$root/scripts/fm_env.sh"
