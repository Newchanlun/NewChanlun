#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2643-r1/repo
pack=f81df3387696f5150830595359090e9ca9c735c9
base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d
p1=c65511dcd20a8f131a0fd85d49203961e0ad2902
p2=9b1485cd636c019c196054e8e16142b9d6965c49
p3=c6fd3fffc2c39f33c1ecba1bd6fa6e1d6df84c69
until git fetch --no-tags --filter=blob:none --depth=1 origin "$pack" "$p1" "$p2" "$p3"; do sleep 2; done
mkdir -p ../frozen ../proof
git ls-tree -r --name-only "$pack" pack/w4-stmts | grep -E 'Fm(20Supp|40aSupp|30Delay|30Settled)|SHA256SUMS' > ../pack-files
git ls-tree -r "$pack" pack/w4-stmts | grep -E 'Fm(20Supp|40aSupp|30Delay|30Settled)|SHA256SUMS' | awk '{print $3}' | git fetch --no-tags --stdin origin
while read -r f; do git show "$pack:$f" > "../frozen/${f##*/}"; done < ../pack-files
for p in "$p1" "$p2" "$p3"; do
 git diff --name-only "$base" HEAD | while read -r f; do
 if git cat-file -e "$p:$f" 2>/dev/null; then git show "$p:$f" > "../proof/${f##*/}"; fi
 done
done
