set -euo pipefail
r=/Users/silencehan/Projects/NewChanlun
ref=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7
git -C "$r" rev-parse "$ref:formal_math"
git -C "$r" archive "$ref" formal_math scripts/fm_env.sh | tar -xf -
