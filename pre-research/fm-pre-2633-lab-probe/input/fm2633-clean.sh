#!/usr/bin/env bash
set -Eeuo pipefail
root=/var/tmp/fm-pre-2633-lab-probe
test -d "$root/repo/.git"
test "$(realpath "$root")" = "$root"
test "$(git -C "$root/repo" rev-parse HEAD)" = 37cb70ab3d02c490e6c244e5d694de530c5bad6b
rm -rf -- "$root"
test ! -e "$root"
