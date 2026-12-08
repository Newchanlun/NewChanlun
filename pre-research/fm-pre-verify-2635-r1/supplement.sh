set -eo pipefail
cd repo
r=c65511dcd20a8f131a0fd85d49203961e0ad2902
git log -2 --format='%H %cI %s' "$r"
for f in CenterBasicsDual ProxyKernelMacd; do
 p="formal_math/Chan/Proofs/$f.lean"
 git show "$r:$p" | grep '^theorem '
 if git show "$r:$p" | grep -nwE 'sorry|admit'; then exit 1; fi
done
git ls-tree -r --name-only origin/wip/fm-pre-research-mirror | grep -E '/fm-pre-w4.*supp.*/REPORT.md'
