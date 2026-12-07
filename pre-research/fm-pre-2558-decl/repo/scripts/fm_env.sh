# 在 Bash 或 Zsh 中 source 此脚本，工具链按 formal_math 的钉选解析。
if [ -n "${ZSH_VERSION:-}" ]; then
  _fm_script=${(%):-%x}
else
  _fm_script=${BASH_SOURCE[0]}
fi

_fm_plain_path() {
  case "$1" in *$'\n'*|*$'\r'*) return 1 ;; esac
}

_fm_real_entry() {
  local target_path=$1 dir next hops=0 CDPATH=
  case "$target_path" in /*) ;; *) target_path=$PWD/$target_path ;; esac
  while [ "$hops" -lt 40 ]; do
    _fm_plain_path "$target_path" || return 1
    # 命令替换会裁掉结尾换行；先保留字节，再拒绝路径自身的换行。
    if [ -n "${ZSH_VERSION:-}" ]; then
      dir=$(builtin cd -q -P -- "${target_path%/*}/" >/dev/null && builtin pwd -P && printf '.') || return 1
    else
      dir=$(builtin cd -P -- "${target_path%/*}/" >/dev/null && builtin pwd -P && printf '.') || return 1
    fi
    dir=${dir%$'\n.'}
    _fm_plain_path "$dir" || return 1
    target_path=${dir%/}/${target_path##*/}
    if [ ! -L "$target_path" ]; then
      if [ -d "$target_path" ]; then
        if [ -n "${ZSH_VERSION:-}" ]; then
          (builtin cd -q -P -- "$target_path" >/dev/null && builtin pwd -P)
        else
          (builtin cd -P -- "$target_path" >/dev/null && builtin pwd -P)
        fi
      else
        [ -e "$target_path" ] && printf '%s\n' "$target_path"
      fi
      return
    fi
    next=$(/usr/bin/readlink -n "$target_path" && printf '.') || return 1
    next=${next%.}
    _fm_plain_path "$next" || return 1
    case "$next" in /*) target_path=$next ;; *) target_path=$dir/$next ;; esac
    hops=$((hops + 1))
  done
  return 1
}

_fm_real_dir() {
  local real
  real=$(_fm_real_entry "$1" && printf '.') || return 1
  real=${real%$'\n.'}
  _fm_plain_path "$real" && [ -d "$real" ] && printf '%s\n' "$real"
}

_fm_real_tool() {
  local tool_path=$1 real dir
  real=$(_fm_real_entry "$tool_path" && printf '.') || return 1
  real=${real%$'\n.'}
  _fm_plain_path "$real" || return 1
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
    bin=$(_fm_real_dir "$1" 2>/dev/null && printf '.') || return 1
    bin=${bin%$'\n.'}
    _fm_safe_paths "$bin" || return 1
    lean_real=$(_fm_real_tool "$bin/lean" && printf '.') || return 1
    lean_real=${lean_real%$'\n.'}
    bin=${lean_real%/*}
    prefix=$(_fm_real_dir "$bin/.." && printf '.') || return 1
    prefix=${prefix%$'\n.'}
  else
    [ -n "$1" ] || return 1
    prefix=$(_fm_real_dir "$1" 2>/dev/null && printf '.') || return 1
    prefix=${prefix%$'\n.'}
    bin=$(_fm_real_dir "$prefix/bin" 2>/dev/null && printf '.') || return 1
    bin=${bin%$'\n.'}
  fi
  _fm_safe_paths "$prefix" || return 1
  _fm_real_dir "$prefix/lib/lean" >/dev/null 2>&1 || return 1
  case "$bin" in *:*|*$'\n'*|*$'\r'*) return 1 ;; esac
  lean_real=$(_fm_real_tool "$bin/lean" && printf '.') &&
    lake_real=$(_fm_real_tool "$bin/lake" && printf '.') || return 1
  lean_real=${lean_real%$'\n.'} lake_real=${lake_real%$'\n.'}
  _fm_safe_paths "$bin" "$lean_real" "$lake_real" || return 1
  lean_version=$(unset LEAN_SYSROOT; PATH="$bin:/usr/bin:/bin" command "$lean_real" --version) &&
    [[ "$lean_version" = "Lean (version $ver,"* ]] || return 1
  lake_version=$(unset LEAN_SYSROOT; PATH="$bin:/usr/bin:/bin" command "$lake_real" --version) &&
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
    physical=$(_fm_real_dir "$entry" 2>/dev/null && printf '.') || return 1
  fi
  physical=${physical%$'\n.'}
  _fm_plain_path "$physical" || return 1
  case "$physical" in "$store_real"/*) ;; *) return 1 ;; esac
  device=$(/usr/bin/stat "$stat_flag" %d "$physical") || return 1
  [ "$device" = "$store_dev" ]
}

_fm_check_lake_devices() {
  # -xdev 不进入子挂载，但仍会检查挂载点本身；stat 批量读取，不跟随链接。
  # 路径始终以独立参数传递，stat 的输出只有设备号，不会裁掉路径尾部字节。
  /usr/bin/find "$target" -xdev -type d -exec /bin/sh -c '
    expected=$1 flag=$2
    shift 2
    devices=$(/usr/bin/stat "$flag" %d "$@") || exit 1
    for entry; do
      IFS= read -r device || exit 1
      if [ "$device" != "$expected" ]; then
        printf "FM: AgentStorage 缓存目录含跨卷挂载点：%s\n" "$entry" >&2
        exit 1
      fi
    done <<EOF
$devices
EOF
  ' fm-stat "$store_dev" "$stat_flag" {} +
}

_fm_check_lake_links() (
  # 不跟随 find 遇到的链接；逐个核对其物理目标，遍历失败也不放行。
  set -o pipefail
  local link
  /usr/bin/find "$target" -xdev -type l -print0 |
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
      if [ ! -f "$link" ]; then
        printf 'FM: AgentStorage 缓存内符号链接只能指向普通文件：%s\n' "$link" >&2
        return 1
      fi
    done
)

_fm_setup() {
  local script=$1 root lake store target actual version hash pin ver elan_home elan_bin tc_bin
  local rest part physical new_path tmp_dir private_tmp= CDPATH=
  local volume store_real store_dev system_dev entry parent platform stat_flag
  local -a forbidden
  for entry in "$script" "$PWD" "${PATH:-}" "${FM_TMPDIR:-}" "${TMPDIR:-}"; do
    if ! _fm_plain_path "$entry"; then
      printf '%s\n' 'FM: 路径不能含换行或回车。' >&2
      return 1
    fi
  done
  case "$script" in */*) parent=${script%/*} ;; *) parent=. ;; esac
  physical=$(_fm_real_dir "$parent" && printf '.') || return 1
  root=$(_fm_real_dir "${physical%$'\n.'}/.." && printf '.') || return 1
  root=${root%$'\n.'}
  forbidden=("$root")
  rest=${FM_FORBID_PATHS:-}:
  while [ -n "$rest" ]; do
    part=${rest%%:*}
    rest=${rest#*:}
    [ -n "$part" ] || continue
    physical=$(_fm_real_entry "$part" 2>/dev/null && printf '.') || {
      printf 'FM: 无法解析 FM_FORBID_PATHS 中的路径：%s\n' "$part" >&2
      return 1
    }
    forbidden+=("${physical%$'\n.'}")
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
  lake=$root/formal_math/.lake
  target=
  platform=$(/usr/bin/uname -s) || return 1
  case "$platform" in
    Darwin) stat_flag=-f ;;
    Linux) stat_flag=-c ;;
  esac
  case "$platform" in # 平台布局
    Darwin)
      volume=/Volumes/AgentStorage
      if [ ! -d "$volume" ] || [ -L "$volume" ] ||
         ! store_real=$(_fm_real_dir "$volume" && printf '.') ||
         ! store_dev=$(/usr/bin/stat "$stat_flag" %d "${store_real%$'\n.'}") ||
         ! system_dev=$(/usr/bin/stat "$stat_flag" %d /System/Volumes/Data) ||
         [ -z "$store_dev" ] || [ -z "$system_dev" ] || [ "$store_dev" = "$system_dev" ]; then
        printf '%s\n' 'FM: AgentStorage 未挂载在独立卷上。' >&2
        return 1
      fi
      store_real=${store_real%$'\n.'}
      store=$volume/fm
      hash=$(printf '%s' "$root" | PATH=/usr/bin:/bin /usr/bin/shasum -a 256) || return 1
      hash=${hash%% *}
      hash=${hash:0:16}
      case "$hash" in
        [0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F][0-9a-fA-F]) ;;
        *) printf '%s\n' 'FM: 计算工作树缓存哈希失败。' >&2; return 1 ;;
      esac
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
      if [ -e "$target" ] && ! { _fm_check_lake_devices && _fm_check_lake_links; }; then
        return 1
      fi
      if [ -L "$lake" ] || [ -e "$lake" ]; then
        if [ ! -L "$lake" ] || ! actual=$(/usr/bin/readlink -n "$lake" && printf '.') ||
           [ "${actual%.}" != "$target" ]; then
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
  # mkdir 前就检查尚不存在的临时目录的最近现存祖先，避免经链接走到控制字符路径。
  parent=$tmp_dir
  while [ ! -e "$parent" ] && [ ! -L "$parent" ]; do
    case "$parent" in */*) parent=${parent%/*}; parent=${parent:-/} ;; *) parent=. ;; esac
  done
  if ! _fm_plain_path "$tmp_dir" || ! _fm_real_dir "$parent" >/dev/null 2>&1; then
    printf 'FM: 无法建立临时目录，路径不可解析或含换行或回车：%s\n' "$tmp_dir" >&2
    return 1
  fi
  actual=${target:-$lake}
  if [ -z "$target" ] && [ -d "$lake" ]; then
    actual=$(_fm_real_dir "$lake" && printf '.') || return 1
    actual=${actual%$'\n.'}
  fi
  # 已有 PATH 项若解析到控制字符路径，不能在探针或导出时把它当成另一个目录。
  rest=${PATH:-}:
  while [ -n "$rest" ]; do
    part=${rest%%:*}
    rest=${rest#*:}
    if [ -d "${part:-.}" ] && [ -x "${part:-.}" ] && ! _fm_real_dir "${part:-.}" >/dev/null 2>&1; then
      printf 'FM: PATH 项无法解析或指向含换行或回车的路径：%s\n' "$part" >&2
      return 1
    fi
  done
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
      _fm_plain_path "$elan_home" || return 1
      if [ -d "$elan_home/bin" ]; then
        elan_bin=$(_fm_real_dir "$elan_home/bin" && printf '.') || return 1
        elan_bin=${elan_bin%$'\n.'}
      else
        elan_bin=$elan_home/bin
      fi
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
  tmp_dir=$(_fm_real_dir "$tmp_dir" && printf '.') || return 1
  tmp_dir=${tmp_dir%$'\n.'}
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
  new_path=$tc_bin
  if [ "${PATH+x}" ]; then
    rest=$PATH:
    while [ -n "$rest" ]; do
      part=${rest%%:*}
      rest=${rest#*:}
      physical=$(_fm_real_dir "${part:-.}" 2>/dev/null && printf '.') || physical=
      physical=${physical%$'\n.'}
      if [ "$physical" != "$tc_bin" ]; then new_path=$new_path:$part; fi
    done
  fi
  printf 'TMPDIR=%s\n.lake=%s\n%s\n' "$tmp_dir" "$actual" "$version" || return 1
  unset LEAN_SYSROOT
  export TMPDIR="$tmp_dir" PATH="$new_path"
  hash -r 2>/dev/null || true
}

if _fm_setup "$_fm_script"; then
  unset -f _fm_setup _fm_check_lake_devices _fm_check_lake_links _fm_on_store _fm_try_toolchain _fm_safe_paths _fm_contains _fm_real_tool _fm_real_dir _fm_real_entry _fm_plain_path
  unset _fm_script
else
  unset -f _fm_setup _fm_check_lake_devices _fm_check_lake_links _fm_on_store _fm_try_toolchain _fm_safe_paths _fm_contains _fm_real_tool _fm_real_dir _fm_real_entry _fm_plain_path
  unset _fm_script
  return 1 2>/dev/null || exit 1
fi
