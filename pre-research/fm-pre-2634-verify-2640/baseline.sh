#!/bin/bash
set -eu -o pipefail
root=/var/tmp/fm-pre-2634-verify-2640
cd "$root/repo"
git diff 6ee0c9cdf6ba31283d94883f2830aa833cde8109 560f76942a500e9bdffdcf0481a212c1fe6d8243 | git patch-id --stable | tee "$root/patch-id.log"
test "$(cut -d' ' -f1 "$root/patch-id.log")" = 5d61110e747425e4b91c33d3aa2799f244647a39
git diff --name-status 6ee0c9cdf6ba31283d94883f2830aa833cde8109 560f76942a500e9bdffdcf0481a212c1fe6d8243 | tee "$root/diff-paths.log"
df -h "$root" | tee "$root/df-orb.log"
