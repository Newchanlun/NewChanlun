# 在 Bash 或 Zsh 中 source 此脚本，工具链按 formal_math 的钉选解析。
if [ -n "${ZSH_VERSION:-}" ]; then
  _fm_script=${(%):-%x}
else
  _fm_script=${BASH_SOURCE[0]}
fi

_fm_setup() {
  local script=$1 root lake store target actual version hash pin ver elan_home elan_bin tc_bin
  local lean_cmd lake_cmd lake_version rest part new_path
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
  if [ -z "${ELAN_HOME:-}" ] && [ -z "${HOME:-}" ]; then
    printf '%s\n' 'FM: 未设置 ELAN_HOME 或 HOME。' >&2
    return 1
  fi
  elan_home=${ELAN_HOME:-$HOME/.elan}
  elan_bin=$elan_home/bin
  tc_bin=$elan_home/toolchains/leanprover--lean4---v$ver/bin
  version=$(
    cd -- "$root/formal_math" || exit 1
    if [ -d "$elan_bin" ]; then
      lean_cmd=$elan_bin/lean
      lake_cmd=$elan_bin/lake
    else
      lean_cmd=$(command -v lean) && lake_cmd=$(command -v lake) || {
        printf '%s\n' 'FM: PATH 中必须同时有 lean 和 lake。' >&2
        exit 1
      }
    fi
    # Elan 代理（包括 Homebrew 等装在其它目录的代理）可能触发下载；只检查已安装的真实程序。
    if [ -d "$elan_bin" ] || [ -e "${lean_cmd%/*}/elan" ] || [ -e "${lake_cmd%/*}/elan" ]; then
      if [ ! -x "$tc_bin/lean" ] || [ ! -x "$tc_bin/lake" ]; then
        printf 'FM: 本地未安装钉选工具链 v%s（需要 %s 下的 lean 和 lake）。\n' "$ver" "$tc_bin" >&2
        exit 1
      fi
      if [ ! -x "$lean_cmd" ] || [ ! -x "$lake_cmd" ]; then
        printf '%s\n' 'FM: Elan 代理目录缺少可执行的 lean 或 lake。' >&2
        exit 1
      fi
      if [ -d "$elan_bin" ] || [ -e "${lean_cmd%/*}/elan" ]; then lean_cmd=$tc_bin/lean; fi
      if [ -d "$elan_bin" ] || [ -e "${lake_cmd%/*}/elan" ]; then lake_cmd=$tc_bin/lake; fi
    fi
    if ! version=$(command "$lean_cmd" --version) || [[ "$version" != "Lean (version $ver,"* ]]; then
      printf 'FM: Lean 版本与钉选 v%s 不符：%s\n' "$ver" "$version" >&2
      exit 1
    fi
    if ! lake_version=$(command "$lake_cmd" --version) ||
       [[ "$lake_version" != *"(Lean version $ver)"* && "$lake_version" != *"(Lean version $ver,"* &&
          "$lake_version" != *"(Lean version $ver "* ]]; then
      printf 'FM: Lake 使用的 Lean 版本与钉选 v%s 不符：%s\n' "$ver" "$lake_version" >&2
      exit 1
    fi
    printf '%s\n' "$version"
  ) || return 1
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
  if [ -d "$elan_bin" ]; then
    new_path=$elan_bin
    if [ "${PATH+x}" ]; then
      rest=$PATH:
      while [ -n "$rest" ]; do
        part=${rest%%:*}
        rest=${rest#*:}
        if [ "$part" != "$elan_bin" ]; then new_path=$new_path:$part; fi
      done
    fi
    export PATH=$new_path
  fi
  actual=$lake
  if [ -d "$lake" ]; then
    actual=$(cd -P -- "$lake" && pwd) || return 1
  fi
  printf 'TMPDIR=%s\n.lake=%s\n%s\n' "$TMPDIR" "$actual" "$version"
}

if _fm_setup "$_fm_script"; then
  unset -f _fm_setup
  unset _fm_script
else
  unset -f _fm_setup
  unset _fm_script
  return 1
fi
