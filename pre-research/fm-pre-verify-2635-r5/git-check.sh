set -euo pipefail
base=ce46b9dbd552095e368e2dd0253bb966b048b5d2
head=12a914d75c67193517c708c9422aee786c8379d6
main=7506cfb45214bad9f934ad536ef555303d2ba845
printf 'patch-id: '
git diff "$base" "$head" | git patch-id --stable
printf 'origin/main: '
git rev-parse origin/main
git merge-base --is-ancestor "$base" "$main"
printf 'commits after bound base: '
git rev-list --count "$base..$main"
for c in $(git rev-list --reverse "$base..$main"); do
  git diff --quiet "$c^1" "$c" -- formal_math/
  printf '%s formal_math unchanged from first parent\n' "$c"
done
