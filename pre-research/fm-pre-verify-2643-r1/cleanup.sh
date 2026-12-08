#!/bin/bash
set -eu
d=/var/tmp/fm-pre-verify-2643-r1
test "$(realpath "$d")" = "$d"
if findmnt -rn -o TARGET | awk -v d="$d" '$0==d||index($0,d"/")==1{found=1} END {exit !found}'; then exit 2; fi
rm -rf -- "$d"
test ! -e "$d"
