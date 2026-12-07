#!/usr/bin/env bash
# 为 Lake 4.36.0 `lake check` / `lake comparator` 生成可执行 COMPARATOR_BWRAP 包装脚本。
#
# 原因：
#   1. Lake 在 Lake/CLI/Check.lean:214-219 用 `env -i <COMPARATOR_BWRAP> ...` 启动 bwrap，
#      环境变量会被清空，因此包装脚本必须把路径字面烤进脚本里；
#   2. 仓内 formal_math/ 下的文件按 precheck.py 规则全部为 100644（不带执行位），
#      而 Lake 的 whichExe 要求 COMPARATOR_BWRAP 可执行，因此本脚本把它写出到仓外临时目录并 chmod 0700；
#   3. Lake 挂载 .lake 时，逐包挂清单工作树与合成 .git；不挂宿主依赖根或 Git config。
#      --offline 剥除 --share-net，以最小系统挂载替换 Lake 的宿主根挂载，并禁嵌套 userns。
set -euo pipefail

out_exe=""
lake_dir=""
packages=""
manifest=""
real_bwrap=""
offline=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --emit) out_exe=${2:?}; shift 2 ;;
    --lake-dir) lake_dir=${2:?}; shift 2 ;;
    --packages) packages=${2:?}; shift 2 ;;
    --manifest) manifest=${2:?}; shift 2 ;;
    --bwrap) real_bwrap=${2:?}; shift 2 ;;
    --offline) offline=1; shift ;;
    *) echo "bwrap_pkgbind.sh: 未知参数: $1" >&2; exit 2 ;;
  esac
done

[ -n "$out_exe" ] || { echo "bwrap_pkgbind.sh: 缺少 --emit" >&2; exit 2; }
if [ -n "$packages" ] && { [ -z "$lake_dir" ] || [ -z "$manifest" ]; }; then
  echo "bwrap_pkgbind.sh: 指定 --packages 时必须同时指定 --lake-dir 和 --manifest" >&2
  exit 2
fi
if [ -z "$real_bwrap" ]; then
  real_bwrap=$(command -v bwrap || true)
fi
[ -n "$real_bwrap" ] && [ -x "$real_bwrap" ] || { echo "bwrap_pkgbind.sh: 找不到可执行的 bwrap" >&2; exit 2; }

if [ -n "$packages" ]; then
  [ -d "$packages" ] && [ ! -L "$packages" ] || { echo "bwrap_pkgbind.sh: 依赖根必须是真实目录" >&2; exit 2; }
  packages=$(cd -P -- "$packages" && pwd)
fi
if [ -n "$lake_dir" ]; then
  mkdir -p -- "$lake_dir"
  lake_dir=$(cd -P -- "$lake_dir" && pwd)
  if [ -n "$packages" ]; then
    mkdir -p -- "$lake_dir/packages"
  fi
fi

q_bwrap=$(printf '%q' "$real_bwrap")
q_lake=$(printf '%q' "$lake_dir")

umask 077
pkg_args=()
if [ -n "$packages" ]; then
  here=$(cd -P -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
  binds="$out_exe.binds"
  python3 -I "$here/materialize.py" package-binds --file "$manifest" --packages "$packages" \
    --out "$out_exe.git" --mount "$lake_dir/packages" >"$binds"
  while IFS= read -r -d '' arg; do pkg_args+=("$arg"); done <"$binds"
  rm -- "$binds"
fi

system_binds=(--ro-bind /usr /usr)
for p in /bin /lib /lib64 /lib32 /sbin; do
  if [ -L "$p" ]; then
    system_binds+=(--symlink "$(readlink "$p")" "$p")
  elif [ -d "$p" ]; then
    system_binds+=(--ro-bind "$p" "$p")
  fi
done
for p in /etc/{ld.so.cache,ld.so.conf,ld.so.conf.d,alternatives,passwd,group}; do
  [ ! -e "$p" ] || system_binds+=(--ro-bind "$p" "$p")
done

quote_args() {
  if [ "$#" -gt 0 ]; then printf '%q ' "$@"; fi
}
cat > "$out_exe" <<EOF
#!/usr/bin/env bash
set -euo pipefail
real_bwrap=${q_bwrap}
lake_dir=${q_lake}
pkg_args=($(quote_args ${pkg_args[@]+"${pkg_args[@]}"}))
system_binds=($(quote_args "${system_binds[@]}"))
offline=${offline}

out=()
saw_lake=0
saw_namespace=0
saw_clearenv=0
saw_command=0
project_cwd=0
while [ "\$#" -gt 0 ]; do
  arg=\$1
  shift
  if [ "\$arg" = "--" ]; then
    if [ "\$project_cwd" = 1 ] && [ "\$saw_lake" = 0 ] && [ "\${#pkg_args[@]}" -ne 0 ]; then
      echo "bwrap_pkgbind: Lake 项目命令没有 .lake 挂载，不能安全注入依赖" >&2
      exit 2
    fi
    if [ "\$saw_lake" = 1 ] && [ "\${#pkg_args[@]}" -ne 0 ]; then out+=("\${pkg_args[@]}"); fi
    if [ "\$offline" = 1 ]; then
      [ "\$saw_namespace" = 1 ] && [ "\$saw_clearenv" = 1 ] || {
        echo "bwrap_pkgbind: 离线命令缺少 --unshare-all 或 --clearenv" >&2; exit 2;
      }
      out+=(--unshare-user --disable-userns --setenv GIT_ALLOW_PROTOCOL "" --setenv LEAN_NUM_THREADS 4)
    fi
    out+=(-- "\$@")
    saw_command=1
    break
  fi
  if [ "\$offline" = 1 ] && [ "\$arg" = "--share-net" ]; then
    continue
  fi
  case "\$arg" in
    --bind|--ro-bind|--dev-bind|--bind-try|--ro-bind-try|--dev-bind-try|--symlink|--setenv|--chmod|--file|--bind-data|--ro-bind-data|--bind-fd|--ro-bind-fd)
      [ "\$#" -ge 2 ] || { echo "bwrap_pkgbind: 缺少参数: \$arg" >&2; exit 2; }
      if [ "\$offline" = 1 ] && [ "\$2" = / ]; then
        [ "\$arg" = --ro-bind ] && [ "\$1" = / ] || { echo "bwrap_pkgbind: 非预期的根挂载" >&2; exit 2; }
        out+=("\${system_binds[@]}")
      else
        out+=("\$arg" "\$1" "\$2")
      fi
      if { [ "\$arg" = "--bind" ] || [ "\$arg" = "--ro-bind" ]; } && [ "\$2" = "\$lake_dir" ]; then
        saw_lake=1
      fi
      shift 2
      ;;
    --tmpfs|--dir|--dev|--proc|--chdir|--unsetenv|--seccomp|--add-seccomp-fd|--info-fd|--json-status-fd|--sync-fd|--block-fd|--userns-block-fd|--hostname|--cap-add|--cap-drop|--uid|--gid|--perms|--size|--remount-ro)
      [ "\$#" -ge 1 ] || { echo "bwrap_pkgbind: 缺少参数: \$arg" >&2; exit 2; }
      out+=("\$arg" "\$1")
      if [ "\$arg" = --chdir ] && [ "\$1/.lake" = "\$lake_dir" ]; then project_cwd=1; fi
      shift
      ;;
    --unshare-all)
      saw_namespace=1
      out+=("\$arg")
      ;;
    --clearenv)
      saw_clearenv=1
      out+=("\$arg")
      ;;
    *)
      out+=("\$arg")
      ;;
  esac
done
[ "\$saw_command" = 1 ] || {
  echo "bwrap_pkgbind: 缺少 -- 命令分隔符" >&2
  exit 2
}
exec "\$real_bwrap" "\${out[@]}"
EOF
chmod 0700 "$out_exe"
