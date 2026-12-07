#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
tar -xzf src.tar.gz -C build --strip-components 1 Newchanlun-NewChanlun-e9407b8/formal_math Newchanlun-NewChanlun-e9407b8/scripts/fm_env.sh

