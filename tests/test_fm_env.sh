#!/usr/bin/env bash
# 独立检验 source 的环境契约；只用临时项目与模拟的钉选工具链。
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
temp=$(mktemp -d "${TMPDIR:-/tmp}/fm-env-test.XXXXXX")
cleanup() {
    if [[ -L "$project/formal_math/.lake" ]]; then
        local target
        target=$(/usr/bin/readlink "$project/formal_math/.lake")
        case "$target" in /Volumes/AgentStorage/fm/lake/fm-env-test.*-*) rmdir -- "$target" ;; esac
    fi
    rm -r -- "$temp"
}
# Darwin 的缓存名以工作树目录名为前缀，给夹具使用专属前缀。
project=$temp/project
if [[ $(uname -s) == Darwin ]]; then
    project=$temp/${temp##*/}
fi
trap cleanup EXIT
mkdir -p "$project/scripts" "$project/formal_math" "$temp/toolchain/bin" "$temp/toolchain/lib/lean"
cp "$root/scripts/fm_env.sh" "$project/scripts/"
echo leanprover/lean4:v4.36.0 > "$project/formal_math/lean-toolchain"
for tool in lean lake; do
    cat > "$temp/toolchain/bin/$tool" <<'TOOL'
#!/bin/sh
case "$0" in
    */lean) echo 'Lean (version 4.36.0, fixture)' ;;
    */lake) echo 'Lake fixture (Lean version 4.36.0)' ;;
esac
TOOL
    chmod +x "$temp/toolchain/bin/$tool"
done
export FM_TOOLCHAIN_PREFIX=$temp/toolchain
script=$project/scripts/fm_env.sh
platform=$(uname -s)

case $platform in
    Linux)
        (
            export FM_TMPDIR="$temp/fm override" TMPDIR="$temp/previous"
            source "$script"
            [[ $TMPDIR == "$FM_TMPDIR" && -w $TMPDIR && ! -e "$temp/previous" ]]
        )
        (
            unset FM_TMPDIR
            export TMPDIR="$temp/previous"
            source "$script"
            [[ $TMPDIR == "$temp/previous" && -w $TMPDIR ]]
        )
        (
            cd "$project"
            export FM_TMPDIR=.rel_tmp
            source "$script"
            [[ $TMPDIR == /* && $TMPDIR -ef .rel_tmp && -w $TMPDIR ]]
            cd formal_math
            [[ $TMPDIR -ef ../.rel_tmp && -w $TMPDIR ]]
        )
        if [[ ( -d /home/workspace/fm && -w /home/workspace/fm ) || -w /home/workspace ]]; then
            printf '%s\n' '回归测试须在 /home/workspace/fm 与 /home/workspace 均不可写的普通 Linux 用户下运行。' >&2
            exit 2
        fi
        (
            unset FM_TMPDIR TMPDIR XDG_CACHE_HOME
            export HOME="$temp/home"
            source "$script"
            [[ $TMPDIR == "$HOME/.cache/newchanlun-fm/tmp" && -w $TMPDIR ]]
        )
        (
            unset FM_TMPDIR TMPDIR
            export HOME="$temp/home" XDG_CACHE_HOME="$temp/xdg cache"
            source "$script"
            [[ $TMPDIR == "$XDG_CACHE_HOME/newchanlun-fm/tmp" && -w $TMPDIR ]]
        )
        (
            : > "$temp/file"
            export FM_TMPDIR="$temp/file"
            rc=0
            source "$script" || rc=$?
            [[ $rc == 1 ]]
        )
        printf '%s\n' 'PASS Linux Bash：FM_TMPDIR（含相对路径）、TMPDIR、普通用户 HOME / XDG 回退与目录失败。'
        ;;
    Darwin)
        for shell in /bin/bash /bin/zsh; do
            "$shell" -c 'source "$1" && [ "$TMPDIR" = /Volumes/AgentStorage/fm/tmp ]' fm-test "$script"
            [[ -L "$project/formal_math/.lake" && -d "$project/formal_math/.lake" ]]
            [[ $(/usr/bin/readlink "$project/formal_math/.lake") == /Volumes/AgentStorage/fm/lake/fm-env-test.*-* ]]
            printf 'PASS macOS %s：固定 AgentStorage TMPDIR 与 .lake 符号链接。\n' "$shell"
        done
        ;;
esac

fail_without_env_changes() (
    export TMPDIR="$temp/caller tmp" PATH="$temp/caller-bin:$PATH"
    local before_tmp=$TMPDIR before_path=$PATH rc=0
    source "$1" >"$temp/failure.out" 2>"$temp/failure.err" || rc=$?
    cat "$temp/failure.err" >&2
    [[ $rc == 1 && $TMPDIR == "$before_tmp" && $PATH == "$before_path" ]] &&
        grep -Fq -- "$2" "$temp/failure.err"
)

# 只改夹具副本的存储位置；Linux 另模拟 Darwin 的平台选择与独立卷前提。
darwin_project=$temp/darwin-project
darwin_script=$darwin_project/scripts/fm_env.sh
export FM_TEST_STORE=$temp/darwin-store
mkdir -p "$darwin_project/scripts" "$darwin_project/formal_math" "$FM_TEST_STORE/tmp"
cp "$project/formal_math/lean-toolchain" "$darwin_project/formal_math/"
store_edit='s|^      store=/Volumes/AgentStorage/fm$|      store=$FM_TEST_STORE|'
if [[ $platform == Linux ]]; then
    sed -e "$store_edit" -e 's|^  case $(/usr/bin/uname -s) in$|  case Darwin in|' \
        -e '/^      if \[ ! -d \/Volumes\/AgentStorage \]/,/^      fi$/d' "$script" > "$darwin_script"
    mkdir "$temp/readonly"
    chmod 0555 "$temp/readonly"
    [[ ! -w "$temp/readonly" ]]
    FM_TMPDIR="$temp/readonly" fail_without_env_changes "$script" '临时目录不可写'
else
    sed -e "$store_edit" "$script" > "$darwin_script"
    chmod 0555 "$FM_TEST_STORE/tmp"
    [[ ! -w "$FM_TEST_STORE/tmp" ]]
    fail_without_env_changes "$darwin_script" '临时目录不可写'
    chmod 0755 "$FM_TEST_STORE/tmp"
fi
printf 'PASS %s：已有只读临时目录退 1，调用者 TMPDIR/PATH 未改变。\n' "$platform"

bad_lake=$darwin_project/formal_math/.lake
ln -s "$temp/wrong-cache" "$bad_lake"
fail_without_env_changes "$darwin_script" '必须是指向'
[[ $(/usr/bin/readlink "$bad_lake") == "$temp/wrong-cache" ]]
printf 'PASS %s：Darwin .lake 链接校验失败退 1，原链接和调用者 TMPDIR/PATH 未改变。\n' "$platform"
