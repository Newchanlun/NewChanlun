#!/bin/bash
set -euo pipefail
o=e0b11622d5113a07ed7ac698a15b4511e9d2dd8d
p=d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d
r=c254192782643cdd938e23afc22132d9a442b33b
b=6ee0c9cdf6ba31283d94883f2830aa833cde8109
h=05352f98e8ecba6f5c013ce3e626a69a597daea4
git diff "$b" "$h" | git patch-id --stable
git show -s --format='%H %P %s' "$o" "$r" "$h" "$b"
git diff --raw -z --no-renames --no-abbrev "$p" "$r" > ../before.raw
git diff --raw -z --no-renames --no-abbrev "$b" "$h" > ../after.raw
cmp ../before.raw ../after.raw
wc -c ../before.raw ../after.raw
git diff --name-status "$b" "$h"
git diff --numstat "$p" "$o"
git diff --numstat "$b" "$h"
git diff --numstat "$o" "$r"
git diff --stat "$p" "$b" | tail -4
git diff --name-status "$p" "$b" | cut -f1,2 | cut -d/ -f1 | sort | uniq -c
git diff "$o" "$r" -- formal_math

