#!/bin/bash
set -eu
p=/var/tmp/fm-pre-verify-2637-r2
test "$p" = "$(realpath "$p")"
test "$(git -C "$p/repo" rev-parse HEAD)" = 05352f98e8ecba6f5c013ce3e626a69a597daea4
if findmnt -rn -o TARGET | grep -E '^/var/tmp/fm-pre-verify-2637-r2(/|$)'; then exit 1; fi
rm -rf -- "$p"
test ! -e "$p"

