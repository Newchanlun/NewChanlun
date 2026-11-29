# 在 Bash 或 Zsh 中 source 此脚本，工具链按 formal_math 的钉选解析。
if [ -n "${ZSH_VERSION:-}" ]; then
  _fm_script=${(%):-%x}
else
  _fm_script=${BASH_SOURCE[0]}
fi

_fm_real_entry() {
  local target_path=$1 dir next hops=0 CDPATH=
  case "$target_path" in /*) ;; *) target_path=$PWD/$target_path ;; esac
  while [ "$hops" -lt 40 ]; do
    if [ -d "$target_path" ]; then
      (cd -P -- "$target_path" && pwd -P)
      return
    fi
    dir=$(cd -P -- "${target_path%/*}/" && pwd -P) || return 1
    target_path=${dir%/}/${target_path##*/}
    if [ ! -L "$target_path" ]; then
      [ -e "$target_path" ] || return 1
      printf '%s\n' "$target_path"
      return
    fi
    next=$(/usr/bin/readlink "$target_path") || return 1
    case "$next" in /*) target_path=$next ;; *) target_path=$dir/$next ;; esac
    hops=$((hops + 1))
  done
  return 1
}

_fm_real_tool() {
  local tool_path=$1 real dir
  real=$(_fm_real_entry "$tool_path") || return 1
  [ -f "$real" ] && [ -x "$real" ] || return 1
  for dir in "${tool_path%/*}" "${real%/*}"; do
    if [ "$dir" = "$elan_bin" ] || [ -e "$dir/elan" ] || [ -L "$dir/elan" ]; then
      return 1
    fi
  done
  printf '%s\n' "$real"
}

# 比较路径及其祖先的文件身份，大小写不敏感的卷也能识别同一路径。
_fm_contains() {
  local ancestor=$1 entry=$2
  while :; do
    [ "$ancestor" -ef "$entry" ] && return 0
    [ "$entry" = / ] && return 1
    entry=${entry%/*}
    entry=${entry:-/}
  done
}

_fm_safe_paths() {
  local entry guard
  for entry in "$@"; do
    for guard in "${forbidden[@]}"; do
      if _fm_contains "$guard" "$entry" || _fm_contains "$entry" "$guard"; then
        return 1
      fi
    done
  done
}

_fm_try_toolchain() {
  local prefix bin lean_real lake_real lean_version lake_version
  # PATH 项可通过链接指向真实 lean；用真实目录里的成套工具。
  if [ "$2" = search ]; then
    bin=$(cd -P -- "$1" 2>/dev/null && pwd -P) || return 1
    _fm_safe_paths "$bin" || return 1
    lean_real=$(_fm_real_tool "$bin/lean") || return 1
    bin=${lean_real%/*}
    prefix=$(cd -P -- "$bin/.." && pwd -P) || return 1
  else
    [ -n "$1" ] || return 1
    prefix=$(cd -P -- "$1" 2>/dev/null && pwd -P) || return 1
    bin=$(cd -P -- "$prefix/bin" 2>/dev/null && pwd -P) || return 1
  fi
  _fm_safe_paths "$prefix" || return 1
  [ -d "$prefix/lib/lean" ] || return 1
  case "$bin" in *:*|*$'\n'*|*$'\r'*) return 1 ;; esac
  lean_real=$(_fm_real_tool "$bin/lean") && lake_real=$(_fm_real_tool "$bin/lake") || return 1
  _fm_safe_paths "$bin" "$lean_real" "$lake_real" || return 1
  lean_version=$(PATH="$bin:/usr/bin:/bin" command "$lean_real" --version) &&
    [[ "$lean_version" = "Lean (version $ver,"* ]] || return 1
  lake_version=$(PATH="$bin:/usr/bin:/bin" command "$lake_real" --version) &&
    [[ "$lake_version" = *"(Lean version $ver)"* || "$lake_version" = *"(Lean version $ver,"* ||
       "$lake_version" = *"(Lean version $ver "* ]] || return 1
  tc_bin=$bin
  version=$lean_version
}

_fm_setup() {
  local script=$1 root lake store target actual version hash pin ver elan_home elan_bin tc_bin
  local rest part physical new_path tmpdir private_tmp= CDPATH=
  local -a forbidden
  root=$(cd -P -- "$(/usr/bin/dirname -- "$script")/.." && pwd -P) || return 1
  forbidden=("$root")
  rest=${FM_FORBID_PATHS:-}:
  while [ -n "$rest" ]; do
    part=${rest%%:*}
    rest=${rest#*:}
    [ -n "$part" ] || continue
    physical=$(_fm_real_entry "$part" 2>/dev/null) || {
      printf 'FM: 无法解析 FM_FORBID_PATHS 中的路径：%s\n' "$part" >&2
      return 1
    }
    forbidden+=("$physical")
  done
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
  elan_bin= tc_bin=
  if [ "${FM_TOOLCHAIN_PREFIX+x}" ]; then
    _fm_try_toolchain "$FM_TOOLCHAIN_PREFIX" pinned || {
      printf 'FM: FM_TOOLCHAIN_PREFIX 未指向允许使用的钉选工具链 v%s。\n' "$ver" >&2
      return 1
    }
  else
    elan_home=${ELAN_HOME:-}
    if [ -z "$elan_home" ] && [ -n "${HOME:-}" ]; then
      elan_home=$HOME/.elan
    fi
    if [ -n "$elan_home" ]; then
      case "$elan_home" in /*) ;; *) elan_home=$PWD/$elan_home ;; esac
      elan_bin=$(cd -P -- "$elan_home/bin" 2>/dev/null && pwd -P) || elan_bin=$elan_home/bin
      _fm_try_toolchain "$elan_home/toolchains/leanprover--lean4---v$ver" pinned || :
    fi
    if [ -z "$tc_bin" ] && [ "${PATH+x}" ]; then
      rest=$PATH:
      while [ -n "$rest" ]; do
        part=${rest%%:*}
        rest=${rest#*:}
        _fm_try_toolchain "${part:-.}" search && break
      done
    fi
    if [ -z "$tc_bin" ]; then
      printf 'FM: 本地未安装钉选工具链 v%s：Elan 安装目录和 PATH 中均未找到匹配的真实 Lean/Lake。\n' "$ver" >&2
      return 1
    fi
  fi
  lake=$root/formal_math/.lake
  case $(/usr/bin/uname -s) in
    Darwin)
      store=/Volumes/AgentStorage/fm
      if [ ! -d /Volumes/AgentStorage ] ||
         [ "$(/usr/bin/stat -f %d /Volumes/AgentStorage)" = "$(/usr/bin/stat -f %d /System/Volumes/Data)" ]; then
        printf '%s\n' 'FM: AgentStorage 未挂载在独立卷上。' >&2
        return 1
      fi
      hash=$(printf '%s' "$root" | PATH=/usr/bin:/bin /usr/bin/shasum -a 256 | /usr/bin/cut -c1-16) || return 1
      target=$store/lake/${root##*/}-$hash
      export TMPDIR=$store/tmp
      /bin/mkdir -p -- "$TMPDIR" "$target" || return 1
      if [ ! -L "$lake" ] && [ ! -e "$lake" ]; then
        /bin/ln -s -- "$target" "$lake" || return 1
      fi
      if [ ! -L "$lake" ] || [ "$(/usr/bin/readlink "$lake")" != "$target" ]; then
        printf 'FM: %s 必须是指向 %s 的符号链接；原件未修改。\n' "$lake" "$target" >&2
        return 1
      fi
      ;;
    Linux)
      if [ -n "${FM_TMPDIR:-}" ]; then
        tmpdir=$FM_TMPDIR
      elif [ -n "${TMPDIR:-}" ]; then
        tmpdir=$TMPDIR
      elif { [ -d /home/workspace/fm ] && [ -w /home/workspace/fm ]; } ||
           [ -w /home/workspace ]; then
        tmpdir=/home/workspace/fm/tmp
      elif [ -n "${HOME:-}" ]; then
        tmpdir=${XDG_CACHE_HOME:-$HOME/.cache}/newchanlun-fm/tmp
      else
        tmpdir=/tmp/fm-tmp-$(/usr/bin/id -u) || return 1
        private_tmp=1
      fi
      if [ -n "$private_tmp" ]; then
        # 公用 /tmp 下的固定名字只接受本用户的普通目录。
        (umask 077; /bin/mkdir -p -- "$tmpdir") &&
          [ ! -L "$tmpdir" ] && [ -d "$tmpdir" ] && [ -O "$tmpdir" ] &&
          /bin/chmod 700 -- "$tmpdir" || {
          printf 'FM: 无法建立私有临时目录：%s\n' "$tmpdir" >&2
          return 1
        }
      elif ! /bin/mkdir -p -- "$tmpdir"; then
        printf 'FM: 无法建立临时目录：%s\n' "$tmpdir" >&2
        return 1
      fi
      tmpdir=$(cd -P -- "$tmpdir" && pwd) || return 1
      if [ ! -d "$tmpdir" ] || [ ! -w "$tmpdir" ]; then
        printf 'FM: 临时目录不可写：%s\n' "$tmpdir" >&2
        return 1
      fi
      export TMPDIR=$tmpdir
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
  unset -f _fm_setup _fm_try_toolchain _fm_safe_paths _fm_contains _fm_real_tool _fm_real_entry
  unset _fm_script
else
  unset -f _fm_setup _fm_try_toolchain _fm_safe_paths _fm_contains _fm_real_tool _fm_real_entry
  unset _fm_script
  return 1
fi
