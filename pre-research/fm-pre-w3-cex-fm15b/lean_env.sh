# 在 Orb 中从任务目录调用。只给前端现成的依赖 olean，不调用 Lake 构建依赖。
export ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export PRJ="$ROOT/build/formal_math"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_PATH="$PRJ/.lake/build/lib/lean"
for lib in "$PRJ"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
cd "$PRJ"

