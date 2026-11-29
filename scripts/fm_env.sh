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
    # 命令替换会裁掉结尾换行；保留路径本身的换行以免检查到另一个同名条目。
    dir=$(cd -P -- "${target_path%/*}/" && pwd -P && printf '.') || return 1
    dir=${dir%$'\n.'}
    target_path=${dir%/}/${target_path##*/}
    if [ ! -L "$target_path" ]; then
      [ -e "$target_path" ] || return 1
      printf '%s\n' "$target_path"
      return
    fi
    next=$(/usr/bin/readlink -n "$target_path" && printf '.') || return 1
    next=${next%.}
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

_fm_on_store() {
  local entry=$1 physical device
  if [ "${2:-}" = link ]; then
    physical=$(_fm_real_entry "$entry" 2>/dev/null && printf '.') || return 1
  else
    physical=$(cd -P -- "$entry" 2>/dev/null && pwd -P && printf '.') || return 1
  fi
  physical=${physical%$'\n.'}
  case "$physical" in "$store_real"/*) ;; *) return 1 ;; esac
  device=$(/usr/bin/stat -f %d "$physical") || return 1
  [ "$device" = "$store_dev" ]
}

_fm_check_lake_links() (
  # 不跟随 find 遇到的链接；逐个核对其物理目标，遍历失败也不放行。
  set -o pipefail
  local link
  /usr/bin/find "$target" -type l -print0 |
    while IFS= read -r -d '' link; do
      case "$link" in
        "$target"/[Bb][Uu][Ii][Ll][Dd]|"$target"/[Bb][Uu][Ii][Ll][Dd]/*)
          printf 'FM: AgentStorage 构建目录不允许符号链接：%s\n' "$link" >&2
          return 1
          ;;
      esac
      if ! _fm_on_store "$link" link; then
        printf 'FM: AgentStorage 缓存内符号链接悬空或目标不在独立卷内：%s\n' "$link" >&2
        return 1
      fi
    done
)

_fm_setup() {
  local script=$1 root lake store target actual version hash pin ver elan_home elan_bin tc_bin
  local rest part physical new_path tmp_dir private_tmp= CDPATH=
  local volume store_real store_dev system_dev entry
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
  target=
  case $(/usr/bin/uname -s) in
    Darwin)
      volume=/Volumes/AgentStorage
      if [ ! -d "$volume" ] || [ -L "$volume" ] ||
         ! store_real=$(cd -P -- "$volume" && pwd -P) ||
         ! store_dev=$(/usr/bin/stat -f %d "$store_real") ||
         ! system_dev=$(/usr/bin/stat -f %d /System/Volumes/Data) ||
         [ -z "$store_dev" ] || [ -z "$system_dev" ] || [ "$store_dev" = "$system_dev" ]; then
        printf '%s\n' 'FM: AgentStorage 未挂载在独立卷上。' >&2
        return 1
      fi
      store=$volume/fm
      hash=$(printf '%s' "$root" | PATH=/usr/bin:/bin /usr/bin/shasum -a 256 | /usr/bin/cut -c1-16) || return 1
      target=$store/lake/${root##*/}-$hash
      tmp_dir=$store/tmp
      # 任何写入之前，逐级核对已有路径；-L 单独挡住悬空链接。
      for entry in "$store" "$tmp_dir" "$store/lake" "$target" "$target/packages" "$target/config" \
                   "$target/build" "$target/build/lib" "$target/build/lib/lean" "$target/build/ir" "$target/build/bin"; do
        if [ -L "$entry" ] || { [ -e "$entry" ] && ! _fm_on_store "$entry"; }; then
          printf 'FM: AgentStorage 写入目录必须是独立卷内的真实目录：%s\n' "$entry" >&2
          return 1
        fi
      done
      if [ -e "$target" ] && ! _fm_check_lake_links; then
        return 1
      fi
      if [ -L "$lake" ] || [ -e "$lake" ]; then
        if [ ! -L "$lake" ] || ! actual=$(/usr/bin/readlink -n "$lake" && printf '.') ||
           [ "$actual" != "$target." ]; then
          printf 'FM: %s 必须是指向 %s 的符号链接；原件未修改。\n' "$lake" "$target" >&2
          return 1
        fi
        # 已有合法链接允许目标尚未创建；可解析时须在独立卷内。
        if [ -e "$target" ] && ! _fm_on_store "$lake"; then
          printf 'FM: 缓存路径不在 AgentStorage 独立卷内：%s\n' "$lake" >&2
          return 1
        fi
      fi
      ;;
    Linux)
      if [ -n "${FM_TMPDIR:-}" ]; then
        tmp_dir=$FM_TMPDIR
      elif [ -n "${TMPDIR:-}" ]; then
        tmp_dir=$TMPDIR
      elif { [ ! -e /home/workspace/fm ] && [ ! -L /home/workspace/fm ] && [ -w /home/workspace ]; } ||
           { [ -d /home/workspace/fm ] && [ -w /home/workspace/fm ] &&
             { { [ ! -e /home/workspace/fm/tmp ] && [ ! -L /home/workspace/fm/tmp ]; } ||
               { [ -d /home/workspace/fm/tmp ] && [ -w /home/workspace/fm/tmp ]; }; }; }; then
        tmp_dir=/home/workspace/fm/tmp
      elif [ -n "${HOME:-}" ]; then
        tmp_dir=${XDG_CACHE_HOME:-$HOME/.cache}/newchanlun-fm/tmp
      else
        tmp_dir=/tmp/fm-tmp-$(/usr/bin/id -u) || return 1
        private_tmp=1
      fi
      ;;
    *) printf '%s\n' 'FM: 仅支持 macOS 与 Linux。' >&2; return 1 ;;
  esac
  if [ -n "$private_tmp" ]; then
    # 公用 /tmp 下的固定名字只接受本用户的普通目录。
    (umask 077; /bin/mkdir -p -- "$tmp_dir") &&
      [ ! -L "$tmp_dir" ] && [ -d "$tmp_dir" ] && [ -O "$tmp_dir" ] &&
      /bin/chmod 700 -- "$tmp_dir" || {
      printf 'FM: 无法建立私有临时目录：%s\n' "$tmp_dir" >&2
      return 1
    }
  elif ! /bin/mkdir -p -- "$tmp_dir"; then
    printf 'FM: 无法建立临时目录：%s\n' "$tmp_dir" >&2
    return 1
  fi
  if [ ! -d "$tmp_dir" ] || [ ! -w "$tmp_dir" ]; then
    printf 'FM: 临时目录不可写：%s\n' "$tmp_dir" >&2
    return 1
  fi
  tmp_dir=$(cd -P -- "$tmp_dir" && pwd -P) || return 1
  if [ -n "$target" ]; then
    /bin/mkdir -p -- "$target" || return 1
    if ! _fm_on_store "$tmp_dir" || ! _fm_on_store "$target"; then
      printf 'FM: 临时目录或缓存目标不在 AgentStorage 独立卷内。\n' >&2
      return 1
    fi
    if [ ! -L "$lake" ] && [ ! -e "$lake" ]; then
      /bin/ln -s -- "$target" "$lake" || return 1
    fi
    if ! _fm_on_store "$lake"; then
      printf 'FM: 缓存路径不在 AgentStorage 独立卷内：%s\n' "$lake" >&2
      return 1
    fi
  fi
  actual=$lake
  if [ -d "$lake" ]; then
    actual=$(cd -P -- "$lake" && pwd -P) || return 1
  fi
  new_path=$tc_bin
  if [ "${PATH+x}" ]; then
    rest=$PATH:
    while [ -n "$rest" ]; do
      part=${rest%%:*}
      rest=${rest#*:}
      physical=$(cd -P -- "${part:-.}" 2>/dev/null && pwd -P) || physical=
      if [ "$physical" != "$tc_bin" ]; then new_path=$new_path:$part; fi
    done
  fi
  printf 'TMPDIR=%s\n.lake=%s\n%s\n' "$tmp_dir" "$actual" "$version" || return 1
  export TMPDIR="$tmp_dir" PATH="$new_path"
  hash -r 2>/dev/null || true
}

if _fm_setup "$_fm_script"; then
  unset -f _fm_setup _fm_check_lake_links _fm_on_store _fm_try_toolchain _fm_safe_paths _fm_contains _fm_real_tool _fm_real_entry
  unset _fm_script
else
  unset -f _fm_setup _fm_check_lake_links _fm_on_store _fm_try_toolchain _fm_safe_paths _fm_contains _fm_real_tool _fm_real_entry
  unset _fm_script
  return 1
fi
