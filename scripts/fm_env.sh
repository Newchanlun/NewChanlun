# 在 Bash 或 Zsh 中 source 此脚本，工具链按 formal_math 的钉选解析。
if [ -n "${ZSH_VERSION:-}" ]; then
  _fm_script=${(%):-%x}
else
  _fm_script=${BASH_SOURCE[0]}
fi

_fm_real_executable() {
  local path=$1 dir next hops=0 CDPATH=
  while [ "$hops" -lt 40 ]; do
    dir=$(cd -P -- "${path%/*}" && pwd) || return 1
    path=$dir/${path##*/}
    if [ ! -L "$path" ]; then
      [ -f "$path" ] && [ -x "$path" ] || return 1
      printf '%s\n' "$path"
      return
    fi
    next=$(readlink "$path") || return 1
    case "$next" in /*) path=$next ;; *) path=$dir/$next ;; esac
    hops=$((hops + 1))
  done
  return 1
}

_fm_real_tool() {
  local path=$1 real dir
  real=$(_fm_real_executable "$path") || return 1
  for dir in "${path%/*}" "${real%/*}"; do
    if [ "$dir" = "$elan_bin" ] || [ -e "$dir/elan" ] || [ -L "$dir/elan" ]; then
      return 1
    fi
  done
  printf '%s\n' "$real"
}

_fm_try_toolchain() {
  local bin=$1 lean_real lean_version lake_version
  bin=$(cd -P -- "$bin" 2>/dev/null && pwd) || return 1
  lean_real=$(_fm_real_tool "$bin/lean") || return 1
  # PATH 项可通过链接指向真实 lean；用真实目录里的成套工具。
  if [ "$2" = path ]; then bin=${lean_real%/*}; fi
  case "$bin" in *:*|*$'\n'*|*$'\r'*) return 1 ;; esac
  [ -d "$bin/../lib/lean" ] &&
    _fm_real_tool "$bin/lean" >/dev/null && _fm_real_tool "$bin/lake" >/dev/null || return 1
  lean_version=$(command "$bin/lean" --version) && [[ "$lean_version" = "Lean (version $ver,"* ]] || return 1
  lake_version=$(command "$bin/lake" --version) &&
    [[ "$lake_version" = *"(Lean version $ver)"* || "$lake_version" = *"(Lean version $ver,"* ||
       "$lake_version" = *"(Lean version $ver "* ]] || return 1
  tc_bin=$bin
  version=$lean_version
}

_fm_setup() {
  local script=$1 root lake store target actual version hash pin ver elan_home elan_bin tc_bin
  local rest part physical new_path CDPATH=
  root=$(cd -P -- "$(dirname -- "$script")/.." && pwd) || return 1
  if [ ! -f "$root/formal_math/lean-toolchain" ] || [ ! -r "$root/formal_math/lean-toolchain" ]; then
    printf '%s\n' 'FM: 无法读取 formal_math/lean-toolchain。' >&2
    return 1
  fi
  # 读到 NUL 表示文件不是纯文本；读到 EOF 则保留末尾换行以检查行数。
  pin=
  if IFS= read -r -d '' pin < "$root/formal_math/lean-toolchain"; then pin=; fi
  pin=${pin%$'\n'}
  case "$pin" in
    leanprover/lean4:v[0-9]*) ver=${pin#leanprover/lean4:v} ;;
    *) ver= ;;
  esac
  case "$ver" in
    ''|*[!0-9A-Za-z.-]*)
      printf '%s\n' 'FM: formal_math/lean-toolchain 必须是 leanprover/lean4:v<版本>。' >&2
      return 1
      ;;
  esac
  elan_home=${ELAN_HOME:-}
  if [ -z "$elan_home" ] && [ -n "${HOME:-}" ]; then
    elan_home=$HOME/.elan
  fi
  elan_bin= tc_bin=
  if [ -n "$elan_home" ]; then
    case "$elan_home" in /*) ;; *) elan_home=$PWD/$elan_home ;; esac
    elan_bin=$(cd -P -- "$elan_home/bin" 2>/dev/null && pwd) || elan_bin=$elan_home/bin
    _fm_try_toolchain "$elan_home/toolchains/leanprover--lean4---v$ver/bin" pinned || :
  fi
  if [ -z "$tc_bin" ] && [ "${PATH+x}" ]; then
    rest=$PATH:
    while [ -n "$rest" ]; do
      part=${rest%%:*}
      rest=${rest#*:}
      _fm_try_toolchain "${part:-.}" path && break
    done
  fi
  if [ -z "$tc_bin" ]; then
    printf 'FM: 本地未安装钉选工具链 v%s：Elan 安装目录和 PATH 中均未找到匹配的真实 Lean/Lake。\n' "$ver" >&2
    return 1
  fi
  lake=$root/formal_math/.lake
  case $(uname -s) in
    Darwin)
      store=/Volumes/AgentStorage/fm
      if [ ! -d /Volumes/AgentStorage ] ||
         [ "$(stat -f %d /Volumes/AgentStorage)" = "$(stat -f %d /System/Volumes/Data)" ]; then
        printf '%s\n' 'FM: AgentStorage 未挂载在独立卷上。' >&2
        return 1
      fi
      hash=$(printf '%s' "$root" | shasum -a 256 | cut -c1-16) || return 1
      target=$store/lake/${root##*/}-$hash
      export TMPDIR=$store/tmp
      mkdir -p -- "$TMPDIR" "$target" || return 1
      if [ ! -L "$lake" ] && [ ! -e "$lake" ]; then
        ln -s -- "$target" "$lake" || return 1
      fi
      if [ ! -L "$lake" ] || [ "$(readlink "$lake")" != "$target" ]; then
        printf 'FM: %s 必须是指向 %s 的符号链接；原件未修改。\n' "$lake" "$target" >&2
        return 1
      fi
      ;;
    Linux)
      export TMPDIR=/home/workspace/fm/tmp
      mkdir -p -- "$TMPDIR" || return 1
      ;;
    *) printf '%s\n' 'FM: 仅支持 macOS 与 Linux。' >&2; return 1 ;;
  esac
  if [ -n "$tc_bin" ]; then
    new_path=$tc_bin
    if [ "${PATH+x}" ]; then
      rest=$PATH:
      while [ -n "$rest" ]; do
        part=${rest%%:*}
        rest=${rest#*:}
        physical=$(cd -P -- "${part:-.}" 2>/dev/null && pwd) || physical=
        if [ "$physical" != "$tc_bin" ]; then new_path=$new_path:$part; fi
      done
    fi
    export PATH=$new_path
    hash -r 2>/dev/null || true
  fi
  actual=$lake
  if [ -d "$lake" ]; then
    actual=$(cd -P -- "$lake" && pwd) || return 1
  fi
  printf 'TMPDIR=%s\n.lake=%s\n%s\n' "$TMPDIR" "$actual" "$version"
}

if _fm_setup "$_fm_script"; then
  unset -f _fm_setup _fm_try_toolchain _fm_real_tool _fm_real_executable
  unset _fm_script
else
  unset -f _fm_setup _fm_try_toolchain _fm_real_tool _fm_real_executable
  unset _fm_script
  return 1
fi
