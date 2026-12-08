#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2643-r1/repo/formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
lake env lean "$1"
