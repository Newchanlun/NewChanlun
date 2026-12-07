#!/usr/bin/env bash
# 独立检验 source 的环境契约；只用临时项目与模拟的钉选工具链。
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
platform=$(uname -s)
permissions_runner=(/bin/bash)
permissions_uid=$(id -u)
permissions_available=1
temp_parent=${TMPDIR:-/tmp}
if [[ $platform == Linux && $permissions_uid == 0 ]]; then
    if command -v setpriv >/dev/null &&
       setpriv --reuid=65534 --regid=65534 --clear-groups /bin/bash -c '[[ $(id -u) == 65534 ]]'; then
        permissions_runner=(setpriv --reuid=65534 --regid=65534 --clear-groups /bin/bash)
        permissions_uid=65534
    elif command -v runuser >/dev/null &&
         runuser -u nobody -- /bin/bash -c '[[ $(id -u) != 0 ]]'; then
        permissions_runner=(runuser -u nobody -- /bin/bash)
        permissions_uid=$(id -u nobody)
    else
        permissions_available=0
        printf '%s\n' 'SKIP Linux 权限夹具：root 环境无法以非特权用户运行。' >&2
    fi
    # 调用方的 TMPDIR 可能在 root 私有目录下；不修改夹具之外的权限。
    if [[ $permissions_available == 1 ]] &&
       ! "${permissions_runner[@]}" -c '[[ -x $1 ]]' fm-test "$temp_parent"; then
        temp_parent=/tmp
    fi
fi
temp=$(mktemp -d "$temp_parent/fm-env-test.XXXXXX")
temp=$(cd -P -- "$temp" && pwd -P)
fixture_volume=
hash_16() {
    local out
    if [[ $platform == Linux ]]; then
        out=$(printf '%s' "$1" | /usr/bin/sha256sum)
    else
        out=$(printf '%s' "$1" | /usr/bin/shasum -a 256)
    fi
    out=${out%% *}
    printf '%s' "${out:0:16}"
}
cleanup() {
    if [[ -L "$project/formal_math/.lake" ]]; then
        local target
        target=$(/usr/bin/readlink "$project/formal_math/.lake")
        case "$target" in /Volumes/AgentStorage/fm/lake/fm-env-test.*-*) rmdir -- "$target" ;; esac
    fi
    if [[ -n $fixture_volume && -e $fixture_volume ]]; then
        find "$fixture_volume" -type d -exec chmod u+rwx -- {} + 2>/dev/null || true
        rm -r -- "$fixture_volume"
    fi
    if [[ -e $temp ]]; then
        find "$temp" -type d -exec chmod u+rwx -- {} + 2>/dev/null || true
        rm -r -- "$temp"
    fi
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

# 两个工具目标只差一个换行字节；哪一个被探测都会留下标记。
bad_toolchain=$temp/bad-toolchain
newline_dir=$temp/line$'\n'
cr_dir=$temp/cr$'\r'
mkdir -p "$bad_toolchain/bin" "$bad_toolchain/lib/lean" "$bad_toolchain/real" "$temp/line" "$newline_dir" "$cr_dir"
for tool in "$bad_toolchain/real/lean" "$bad_toolchain/real/lean"$'\n'; do
    cat > "$tool" <<'TOOL'
#!/bin/sh
printf '%s\n' "$0" >> "$FM_TEST_TOOL_MARKER"
echo 'Lean (version 4.36.0, fixture)'
TOOL
    chmod +x "$tool"
done
ln -s ../real/lean$'\n' "$bad_toolchain/bin/lean"
cp "$temp/toolchain/bin/lake" "$bad_toolchain/bin/lake"
ln -s "$newline_dir" "$temp/temp-alias"
shells=(/bin/bash)
if [[ $platform == Darwin ]]; then shells+=(/bin/zsh); fi
for shell in "${shells[@]}"; do
    for variant in tool FM_TMPDIR TMPDIR cr; do
        "$shell" -c '
            unset FM_TMPDIR
            export PATH="$2/caller-bin:$PATH" TMPDIR="$2" FM_TEST_TOOL_MARKER="$2/probed"
            case "$3" in
                tool) export FM_TOOLCHAIN_PREFIX="$2/bad-toolchain" ;;
                FM_TMPDIR) export FM_TMPDIR="$4" ;;
                TMPDIR) export TMPDIR="$4" ;;
                cr) export FM_TMPDIR="$5" ;;
            esac
            before_tmp=$TMPDIR before_path=$PATH rc=0
            source "$1" || rc=$?
            [ "$rc" = 1 ] && [ "$TMPDIR" = "$before_tmp" ] && [ "$PATH" = "$before_path" ] &&
                [ ! -e "$FM_TEST_TOOL_MARKER" ]
        ' fm-test "$script" "$temp" "$variant" "$newline_dir" "$cr_dir"
        printf 'PASS %s %s：拒绝 %s 路径，两个探针候选均未运行，TMPDIR/PATH 未改。\n' "$platform" "$shell" "$variant"
    done
done

case $platform in
    Linux)
        (
            export FM_TMPDIR="$temp/fm override" TMPDIR="$temp/previous"
            export PATH="$temp/caller-bin:$temp/toolchain/bin:$PATH:$temp/toolchain/bin"
            export LEAN_SYSROOT="$temp/stale-sysroot"
            source "$script"
            [[ $TMPDIR == "$FM_TMPDIR" && -w $TMPDIR && ! -e "$temp/previous" ]]
            [[ $PATH == "$temp/toolchain/bin:"* && ":${PATH#"$temp/toolchain/bin:"}:" != *":$temp/toolchain/bin:"* ]]
            [[ $(command -v lean) == "$temp/toolchain/bin/lean" && $(command -v lake) == "$temp/toolchain/bin/lake" ]]
            [[ -z ${LEAN_SYSROOT+x} && -z ${_fm_script+x} ]]
            ! declare -F | grep -Fq ' _fm_'
        )
        (
            unset FM_TMPDIR
            export TMPDIR="$temp/previous"
            source "$script"
            [[ $TMPDIR == "$temp/previous" && -w $TMPDIR && $PATH == "$temp/toolchain/bin:"* ]]
        )
        (
            cd "$project"
            export FM_TMPDIR=.rel_tmp
            source "$script"
            [[ $TMPDIR == /* && $TMPDIR -ef .rel_tmp && -w $TMPDIR && $PATH == "$temp/toolchain/bin:"* ]]
            cd formal_math
            [[ $TMPDIR -ef ../.rel_tmp && -w $TMPDIR ]]
        )
        (
            : > "$temp/file"
            export FM_TMPDIR="$temp/file" LEAN_SYSROOT="$temp/stale-sysroot"
            rc=0
            source "$script" || rc=$?
            [[ $rc == 1 && $LEAN_SYSROOT == "$temp/stale-sysroot" ]]
        )
        printf '%s\n' 'PASS Linux Bash：FM_TMPDIR（含相对路径）、TMPDIR、PATH 去重、LEAN_SYSROOT 清理与目录失败。'
        ;;
    Darwin)
        for shell in /bin/bash /bin/zsh; do
            "$shell" -c '
                export PATH="$2/caller-bin:$2/toolchain/bin:$PATH:$2/toolchain/bin"
                export LEAN_SYSROOT="$2/stale-sysroot"
                source "$1" && [ "$TMPDIR" = /Volumes/AgentStorage/fm/tmp ] &&
                case "$PATH" in "$2/toolchain/bin:"*) ;; *) exit 1 ;; esac &&
                case ":${PATH#"$2/toolchain/bin:"}:" in *":$2/toolchain/bin:"*) exit 1 ;; esac &&
                [ "$(command -v lean)" = "$2/toolchain/bin/lean" ] &&
                [ "$(command -v lake)" = "$2/toolchain/bin/lake" ] &&
                [ -z "${LEAN_SYSROOT+x}" ] && [ -z "${_fm_script+x}" ] &&
                ! typeset -f _fm_setup _fm_real_entry >/dev/null 2>&1
            ' fm-test "$script" "$temp"
            [[ -L "$project/formal_math/.lake" && -d "$project/formal_math/.lake" ]]
            [[ $(/usr/bin/readlink "$project/formal_math/.lake") == /Volumes/AgentStorage/fm/lake/fm-env-test.*-* ]]
            printf 'PASS macOS %s：固定 AgentStorage TMPDIR、.lake 链接、PATH 去重、LEAN_SYSROOT 与符号清理。\n' "$shell"
        done
        ;;
esac

# 不依赖宿主 /home/workspace：把 Linux 分支的固定路径改写到夹具，使用真实权限检查。
linux_script=$project/scripts/fm_env_linux_fixture.sh
sed -e 's|^  case "\$platform" in # 平台布局$|  case Linux in|' \
    -e 's|/home/workspace|"$FM_TEST_WORKSPACE"|g' "$script" > "$linux_script"
(
    unset FM_TMPDIR TMPDIR XDG_CACHE_HOME
    export HOME="$temp/home" FM_TEST_WORKSPACE="$temp/missing/workspace"
    source "$linux_script"
    [[ $TMPDIR == "$HOME/.cache/newchanlun-fm/tmp" && -w $TMPDIR ]]
)
(
    unset FM_TMPDIR TMPDIR
    export HOME="$temp/home" XDG_CACHE_HOME="$temp/xdg cache" FM_TEST_WORKSPACE="$temp/missing/workspace"
    source "$linux_script"
    [[ $TMPDIR == "$XDG_CACHE_HOME/newchanlun-fm/tmp" && -w $TMPDIR ]]
)
printf '%s\n' 'PASS Linux 工作区缺失：HOME / XDG 回退。'
# TMPDIR 表面没有换行，但最近现存祖先的物理路径含换行；不能先 mkdir。
(
    export FM_TMPDIR="$temp/temp-alias/never-created" FM_TEST_TOOL_MARKER="$temp/probed"
    before_tmp=${TMPDIR-} before_path=$PATH rc=0
    source "$linux_script" || rc=$?
    [[ $rc == 1 && ${TMPDIR-} == "$before_tmp" && $PATH == "$before_path" && ! -e "$newline_dir/never-created" ]]
)
printf 'PASS %s：拒绝 TMPDIR 的物理换行路径，不创建目录或修改环境。\n' "$platform"
permissions=$temp/permissions
mkdir "$permissions"
if [[ $permissions_uid != "$(id -u)" ]]; then
    chmod 0755 "$temp"
    chown "$permissions_uid" "$permissions"
fi
if [[ $permissions_available == 1 ]]; then
    for variant in readonly-fm readonly-tmp dangling-fm absent-fm writable-fm; do
        "${permissions_runner[@]}" -eu -c '
            unset FM_TMPDIR TMPDIR
            export FM_TOOLCHAIN_PREFIX=$1 FM_TEST_WORKSPACE="$2/workspace-$4" XDG_CACHE_HOME="$2/cache-$4"
            mkdir "$FM_TEST_WORKSPACE"
            [[ -w $FM_TEST_WORKSPACE ]]
            fm=$FM_TEST_WORKSPACE/fm
            case "$4" in
                readonly-fm) mkdir "$fm"; chmod 0555 "$fm"; [[ ! -w $fm ]];;
                readonly-tmp) mkdir -p "$fm/tmp"; chmod 0555 "$fm/tmp"; [[ ! -w $fm/tmp ]];;
                dangling-fm) ln -s "$2/not-found" "$fm";;
                writable-fm) mkdir -p "$fm/tmp";;
            esac
            expected=$XDG_CACHE_HOME/newchanlun-fm/tmp
            case "$4" in absent-fm|writable-fm) expected=$fm/tmp ;; esac
            source "$3"
            [[ $TMPDIR == "$expected" && -w $TMPDIR ]]
            case "$4" in
                readonly-fm) [[ ! -e $fm/tmp ]];;
                dangling-fm) [[ -L $fm && ! -e $fm ]];;
            esac
            printf "PASS Linux 临时目录选择：%s（uid=%s）。\n" "$4" "$(id -u)"
        ' fm-test "$FM_TOOLCHAIN_PREFIX" "$permissions" "$linux_script" "$variant"
    done
fi

fail_without_env_changes() (
    export TMPDIR="$temp/caller tmp" PATH="$temp/caller-bin:$PATH"
    local before_tmp=$TMPDIR before_path=$PATH rc=0
    source "$1" >"$temp/failure.out" 2>"$temp/failure.err" || rc=$?
    cat "$temp/failure.err" >&2
    [[ $rc == 1 && $TMPDIR == "$before_tmp" && $PATH == "$before_path" ]] &&
        grep -Fq -- "$2" "$temp/failure.err"
)

# 只改夹具副本的卷根；Linux 另模拟 Darwin 的平台选择与独立卷前提。
darwin_project=$temp/darwin-project
darwin_script=$darwin_project/scripts/fm_env.sh
mkdir -p "$darwin_project/scripts" "$darwin_project/formal_math"
cp "$project/formal_math/lean-toolchain" "$darwin_project/formal_math/"
volume_edit='s|^      volume=/Volumes/AgentStorage$|      volume=$FM_TEST_VOLUME|'
if [[ $platform == Linux ]]; then
    fixture_volume=$temp/darwin-volume
    mkdir -p "$fixture_volume/fm/tmp"
    sed -e "$volume_edit" -e 's|^  case "\$platform" in # 平台布局$|  case Darwin in|' \
        -e 's|/usr/bin/shasum -a 256|/usr/bin/sha256sum|g' \
        -e '/^      if \[ ! -d "\$volume" \]/,/^      fi$/c\
      store_real=$volume; store_dev=$(/usr/bin/stat -c %d "$volume")
' "$script" > "$darwin_script"
else
    fixture_volume=$(mktemp -d /Volumes/AgentStorage/fm/tmp/fm-env-volume.XXXXXX)
    mkdir -p "$fixture_volume/fm/tmp"
    sed -e "$volume_edit" "$script" > "$darwin_script"
fi
export FM_TEST_VOLUME=$fixture_volume

case $platform in
    Linux)
        if [[ $permissions_available == 1 ]]; then
            "${permissions_runner[@]}" -eu -c '
                readonly_dir=$2/readonly
                mkdir "$readonly_dir"
                chmod 0555 "$readonly_dir"
                [[ ! -w $readonly_dir ]]
                export FM_TOOLCHAIN_PREFIX=$1 FM_TMPDIR=$readonly_dir
                export TMPDIR="$2/caller tmp" PATH="$2/caller-bin:$PATH"
                before_tmp=$TMPDIR before_path=$PATH rc=0
                source "$3" >"$2/failure.out" 2>"$2/failure.err" || rc=$?
                cat "$2/failure.err" >&2
                [[ $rc == 1 && $TMPDIR == "$before_tmp" && $PATH == "$before_path" ]]
                grep -Fq -- "临时目录不可写" "$2/failure.err"
                printf "PASS Linux：已有只读临时目录退 1（uid=%s），调用者 TMPDIR/PATH 未改变。\n" "$(id -u)"
            ' fm-test "$FM_TOOLCHAIN_PREFIX" "$permissions" "$script"
        fi
        ;;
    Darwin)
        chmod 0555 "$fixture_volume/fm/tmp"
        [[ ! -w "$fixture_volume/fm/tmp" ]]
        fail_without_env_changes "$darwin_script" '临时目录不可写'
        chmod 0755 "$fixture_volume/fm/tmp"
        printf 'PASS %s：已有只读临时目录退 1，调用者 TMPDIR/PATH 未改变。\n' "$platform"
        ;;
esac

bad_lake=$darwin_project/formal_math/.lake
ln -s "$temp/wrong-cache" "$bad_lake"
fail_without_env_changes "$darwin_script" '必须是指向'
[[ $(/usr/bin/readlink "$bad_lake") == "$temp/wrong-cache" ]]
printf 'PASS %s：Darwin .lake 链接校验失败退 1，原链接和调用者 TMPDIR/PATH 未改变。\n' "$platform"

if [[ $platform == Darwin ]]; then
    hash=$(hash_16 "$darwin_project")
    target_name=${darwin_project##*/}-$hash
    mkdir "$temp/outside"
    for shell in /bin/bash /bin/zsh; do
        for component in fm fm/tmp fm/lake "fm/lake/$target_name" cross-tmp cross-target \
                         cross-build cross-packages cross-build-lib cross-build-module dangling-build-module \
                         store-build-module cross-package-sub dangling-package-sub escape-package-sub \
                         escape-package-file-newline; do
            FM_TEST_VOLUME=$(mktemp -d "$fixture_volume/volume.XXXXXX")
            expected_lake=$FM_TEST_VOLUME/fm/lake/$target_name
            reason='写入目录必须是独立卷内的真实目录'
            case $component in
                cross-tmp) entry=$FM_TEST_VOLUME/fm/tmp; outside=/System/Volumes/Data ;;
                cross-target) entry=$expected_lake; outside=/System/Volumes/Data ;;
                cross-build) entry=$expected_lake/build; outside=/System/Volumes/Data ;;
                cross-packages) entry=$expected_lake/packages; outside=/System/Volumes/Data ;;
                cross-build-lib) entry=$expected_lake/build/lib; outside=/System/Volumes/Data ;;
                cross-build-module|dangling-build-module|store-build-module)
                    entry=$expected_lake/build/lib/lean/Chan
                    reason='构建目录不允许符号链接'
                    case $component in
                        cross-build-module) outside=/System/Volumes/Data ;;
                        dangling-build-module) outside=/System/Volumes/Data/./fm-no-such-${temp##*/} ;;
                        store-build-module) outside=$FM_TEST_VOLUME; [[ -d $outside ]] ;;
                    esac
                    ;;
                cross-package-sub|dangling-package-sub|escape-package-sub)
                    entry=$expected_lake/packages/pkg/sub
                    reason='缓存内符号链接悬空或目标不在独立卷内'
                    case $component in
                        cross-package-sub) outside=/System/Volumes/Data ;;
                        dangling-package-sub) outside=$FM_TEST_VOLUME/absent ;;
                        escape-package-sub) outside=$fixture_volume ;;
                    esac
                    ;;
                escape-package-file-newline)
                    entry=$expected_lake/packages/pkg/README.md
                    outside=$FM_TEST_VOLUME$'\n'/README.md
                    mkdir -p "${outside%/*}" "$FM_TEST_VOLUME/fm"
                    touch "$outside" "$FM_TEST_VOLUME/README.md"
                    reason='缓存内符号链接悬空或目标不在独立卷内'
                    ;;
                *) entry=$FM_TEST_VOLUME/$component; outside=$temp/outside ;;
            esac
            mkdir -p "${entry%/*}"
            ln -s "$outside" "$entry"
            # 原链接书写正确；只有逐级核对才能阻止越卷。
            rm -- "$bad_lake"
            ln -s "$expected_lake" "$bad_lake"
            "$shell" -c '
                export TMPDIR="$2/caller tmp" PATH="$2/caller-bin:$PATH"
                before_tmp=$TMPDIR before_path=$PATH rc=0
                source "$1" >"$2/failure.out" 2>"$2/failure.err" || rc=$?
                cat "$2/failure.err" >&2
                [ "$rc" = 1 ] && [ "$TMPDIR" = "$before_tmp" ] && [ "$PATH" = "$before_path" ] &&
                    grep -Fq -- "$4：$3" "$2/failure.err"
            ' fm-test "$darwin_script" "$temp" "$entry" "$reason"
            [[ $(/usr/bin/readlink "$bad_lake") == "$expected_lake" ]]
            [[ $(/usr/bin/readlink "$entry") == "$outside" ]]
            [[ -L "$FM_TEST_VOLUME/fm/tmp" || ! -e "$FM_TEST_VOLUME/fm/tmp" ]]
            [[ -z $(ls -A "$temp/outside") ]]
            printf 'PASS macOS %s：拒绝 %s 链接，不创建临时目录、不改 .lake 或调用者环境。\n' "$shell" "$component"
        done
        FM_TEST_VOLUME=$(mktemp -d "$fixture_volume/volume.XXXXXX")
        expected_lake=$FM_TEST_VOLUME/fm/lake/$target_name
        batteries=$expected_lake/packages/batteries
        mkdir -p "$batteries/docs"
        printf 'Batteries\n' > "$batteries/README.md"
        ln -s ../README.md "$batteries/docs/README.md"
        rm -- "$bad_lake"
        "$shell" -c 'source "$1" && [ "$TMPDIR" = "$FM_TEST_VOLUME/fm/tmp" ]' fm-test "$darwin_script"
        [[ $(/usr/bin/readlink "$bad_lake") == "$expected_lake" ]]
        [[ $(/usr/bin/readlink "$batteries/docs/README.md") == ../README.md ]]
        printf 'PASS macOS %s：放行独立卷内 Batteries README 相对文件链接。\n' "$shell"
        alternate_lake=$expected_lake$'\n'
        mkdir "$alternate_lake"
        rm -- "$bad_lake"
        ln -s "$alternate_lake" "$bad_lake"
        "$shell" -c '
            export TMPDIR="$2/caller tmp" PATH="$2/caller-bin:$PATH"
            before_tmp=$TMPDIR before_path=$PATH rc=0
            source "$1" >"$2/failure.out" 2>"$2/failure.err" || rc=$?
            [ "$rc" = 1 ] && [ "$TMPDIR" = "$before_tmp" ] && [ "$PATH" = "$before_path" ] &&
                grep -Fq -- "必须是指向" "$2/failure.err"
        ' fm-test "$darwin_script" "$temp"
        [[ $(/usr/bin/readlink -n "$bad_lake" && printf '.') == "$alternate_lake." ]]
        printf 'PASS macOS %s：拒绝换行后缀导致的另一处 .lake 目标，不修改既有链接或环境。\n' "$shell"
    done
fi

target_name=${darwin_project##*/}-$(hash_16 "$darwin_project")
# 即使在同一卷内，也不能用链接把未经遍历的目录或非普通文件带入缓存。
for shell in "${shells[@]}"; do
    FM_TEST_VOLUME=$(mktemp -d "$fixture_volume/link-volume.XXXXXX")
    expected_lake=$FM_TEST_VOLUME/fm/lake/$target_name
    mkdir -p "$expected_lake/packages" "$FM_TEST_VOLUME/other-cache/sub"
    mkfifo "$FM_TEST_VOLUME/cache-fifo"
    rm -- "$bad_lake"
    ln -s "$expected_lake" "$bad_lake"
    linked=$expected_lake/packages/linked_pkg
    for target in other-cache cache-fifo; do
        ln -s "$FM_TEST_VOLUME/$target" "$linked"
        "$shell" -c '
            export TMPDIR="$2/caller tmp" PATH="$2/caller-bin:$PATH"
            before_tmp=$TMPDIR before_path=$PATH rc=0
            source "$1" >"$2/failure.out" 2>"$2/failure.err" || rc=$?
            cat "$2/failure.err" >&2
            [ "$rc" = 1 ] && [ "$TMPDIR" = "$before_tmp" ] && [ "$PATH" = "$before_path" ] &&
                [ ! -e "$FM_TEST_VOLUME/fm/tmp" ] &&
                grep -Fq -- "只能指向普通文件：$3" "$2/failure.err"
        ' fm-test "$darwin_script" "$temp" "$linked"
        rm -- "$linked"
    done
    printf 'PASS %s %s：拒绝同卷目录和 FIFO 链接，不创建临时目录、不改调用者环境。\n' "$platform" "$shell"
    if [[ $platform == Linux ]]; then
        batteries=$expected_lake/packages/batteries
        mkdir -p "$batteries/docs"
        printf 'Batteries\n' > "$batteries/README.md"
        ln -s ../README.md "$batteries/docs/README.md"
        "$shell" -c 'source "$1" && [ "$TMPDIR" = "$FM_TEST_VOLUME/fm/tmp" ]' fm-test "$darwin_script"
        [[ $(/usr/bin/readlink "$batteries/docs/README.md") == ../README.md ]]
        printf '%s\n' 'PASS Linux Bash：放行独立卷内 Batteries README 相对文件链接。'
    fi
done

# 跨卷目录的路径末尾空格和换行都必须原样传给 stat。
export FM_TEST_VOLUME=$fixture_volume
expected_lake=$FM_TEST_VOLUME/fm/lake/$target_name
module=$expected_lake/build/lib/lean/Chan$' \n'
mkdir -p "$module" "${module%$' \n'}"
rm -- "$bad_lake"
ln -s "$expected_lake" "$bad_lake"
mount_probe='
    unset FM_TMPDIR
    export TMPDIR="$2/caller tmp" PATH="$2/caller-bin:$PATH"
    before_tmp=$TMPDIR before_path=$PATH rc=0
    source "$1" >"$2/mount.out" 2>"$2/mount.err" || rc=$?
    expected=$(printf "FM: AgentStorage 缓存目录含跨卷挂载点：%s\n." "$3")
    actual=$(cat "$2/mount.err" && printf ".")
    if [ "$rc" != 1 ] || [ "$TMPDIR" != "$before_tmp" ] || [ "$PATH" != "$before_path" ] ||
       [ "$actual" != "$expected" ]; then
        cat "$2/mount.err" >&2
        exit 1
    fi
'
if [[ $platform == Darwin ]]; then
    # Darwin 夹具只替换指定目录的 st_dev，取自另一真实卷，不要求挂载权限。
    export FM_TEST_DEVICE_ENTRY=$module FM_TEST_STAT=$temp/stat-cross-volume
    cat > "$FM_TEST_STAT" <<'STAT'
#!/bin/sh
flag=$1 format=$2
shift 2
for path; do
    if [ "$path" = "$FM_TEST_DEVICE_ENTRY" ]; then path=/System/Volumes/Data; fi
    /usr/bin/stat "$flag" "$format" "$path" || exit 1
done
STAT
    chmod +x "$FM_TEST_STAT"
    sed -e 's|/usr/bin/stat |"$FM_TEST_STAT" |g' "$darwin_script" > "$darwin_script.devices"
    for shell in "${shells[@]}"; do
        "$shell" -c "$mount_probe" fm-test "$darwin_script.devices" "$temp" "$module"
        printf 'PASS macOS %s：跨卷设备号夹具被拒绝；路径尾字节和环境保持不变。\n' "$shell"
    done
else
    # 挂载局限于夹具的用户与挂载命名空间，不改宿主卷或共享挂载。
    /usr/bin/unshare -Ur -m /bin/bash -c '
        mount -t tmpfs -o size=1m fm-cache-fixture "$1" || exit 1
        exec /bin/bash -c "$2" fm-test "$3" "$4" "$1"
    ' fm-mount "$module" "$mount_probe" "$darwin_script" "$temp"
    printf 'PASS Linux Bash：真实跨卷模块挂载被拒绝；路径尾字节和环境保持不变。\n'
fi
[[ $(/usr/bin/readlink "$bad_lake") == "$expected_lake" ]]

# 覆盖 chpwd 钩子、自定义 cd/pwd、直接执行退出码、PATH 不可进入目录与非 FM_TOOLCHAIN_PREFIX 解析路径。
for shell in "${shells[@]}"; do
    "$shell" -c '
        unset FM_TMPDIR
        export TMPDIR="$2/hook-tmp"
        cd() { printf "hook-cd\n"; builtin cd "$@"; }
        pwd() { printf "hook-pwd\n"; builtin pwd "$@"; }
        if [ -n "${ZSH_VERSION:-}" ]; then
            chpwd() { printf "hook-chpwd\n"; }
        fi
        source "$1" >/dev/null && [ "$TMPDIR" = "$2/hook-tmp" ] &&
            case "$PATH" in "$2/toolchain/bin:"*) ;; *) exit 1 ;; esac
    ' fm-test "$linux_script" "$temp"
    printf 'PASS %s %s：忽略自定义 cd/pwd 与 Zsh chpwd 钩子输出。\n' "$platform" "$shell"

    direct_rc=0
    FM_TMPDIR="$temp/file" "$shell" "$linux_script" >"$temp/direct.out" 2>"$temp/direct.err" || direct_rc=$?
    [[ $direct_rc == 1 ]]
    ! grep -Fq "can only \`return'" "$temp/direct.err"
    ! grep -Fq "can only 'return'" "$temp/direct.err"
    printf 'PASS %s %s：直接执行失败时干净退 1，无 return 报错噪音。\n' "$platform" "$shell"

    "$shell" -c '
        unset FM_TMPDIR
        export TMPDIR="$2/path-nl-tmp" PATH="$2/temp-alias:$PATH"
        before_tmp=$TMPDIR before_path=$PATH rc=0
        source "$1" >"$2/path-nl.out" 2>"$2/path-nl.err" || rc=$?
        [ "$rc" = 1 ] && [ "$TMPDIR" = "$before_tmp" ] && [ "$PATH" = "$before_path" ] &&
            grep -Fq -- "FM: PATH 项无法解析或指向含换行或回车的路径：" "$2/path-nl.err"
    ' fm-test "$linux_script" "$temp"
    printf 'PASS %s %s：PATH 含物理换行目录链接时输出明确 FM 诊断并退 1。\n' "$platform" "$shell"
done

if [[ $permissions_available == 1 ]]; then
    "${permissions_runner[@]}" -eu -c '
        noexec=$2/noexec-path
        mkdir -p "$noexec"
        chmod 0000 "$noexec"
        unset FM_TMPDIR
        export FM_TOOLCHAIN_PREFIX=$1 TMPDIR="$2/noexec-tmp" PATH="$noexec:$PATH"
        source "$3" >/dev/null
        [[ $TMPDIR == "$2/noexec-tmp" && $PATH == "$1/bin:"* ]]
        chmod 0755 "$noexec"
        printf "PASS %s：PATH 含无进入权限目录时不误拒（uid=%s）。\n" "$(uname -s)" "$(id -u)"
    ' fm-test "$FM_TOOLCHAIN_PREFIX" "$permissions" "$linux_script"
fi

# 非 FM_TOOLCHAIN_PREFIX 路径：ELAN_HOME、PATH 搜索、Elan shim 拦截、FM_FORBID_PATHS 与仓库自排除。
elan_home_fx=$temp/elan-home
elan_tc=$elan_home_fx/toolchains/leanprover--lean4---v4.36.0
mkdir -p "$elan_home_fx/bin" "$elan_tc/bin" "$elan_tc/lib/lean"
cp "$temp/toolchain/bin/lean" "$temp/toolchain/bin/lake" "$elan_tc/bin/"
shim_dir=$temp/shim-bin
mkdir -p "$shim_dir"
cp "$temp/toolchain/bin/lean" "$temp/toolchain/bin/lake" "$shim_dir/"
: > "$shim_dir/elan"
chmod +x "$shim_dir/elan"
inside_tc=$project/inside-tc
mkdir -p "$inside_tc/bin" "$inside_tc/lib/lean"
cp "$temp/toolchain/bin/lean" "$temp/toolchain/bin/lake" "$inside_tc/bin/"

for shell in "${shells[@]}"; do
    "$shell" -c '
        unset FM_TOOLCHAIN_PREFIX FM_TMPDIR
        export ELAN_HOME="$2/elan-home" TMPDIR="$2/elan-tmp" PATH="/usr/bin:/bin"
        source "$1" >/dev/null &&
            case "$PATH" in "$2/elan-home/toolchains/leanprover--lean4---v4.36.0/bin:"*) ;; *) exit 1 ;; esac
    ' fm-test "$linux_script" "$temp"

    "$shell" -c '
        unset FM_TOOLCHAIN_PREFIX FM_TMPDIR ELAN_HOME
        export HOME="$2/empty-home" TMPDIR="$2/path-search-tmp" PATH="$2/shim-bin:$2/toolchain/bin:/usr/bin:/bin"
        source "$1" >/dev/null &&
            case "$PATH" in "$2/toolchain/bin:"*) ;; *) exit 1 ;; esac
    ' fm-test "$linux_script" "$temp"

    "$shell" -c '
        unset FM_TOOLCHAIN_PREFIX FM_TMPDIR ELAN_HOME
        export HOME="$2/empty-home" TMPDIR="$2/shim-only-tmp" PATH="$2/shim-bin:/usr/bin:/bin"
        rc=0; source "$1" >/dev/null 2>"$2/shim.err" || rc=$?
        [ "$rc" = 1 ] && grep -Fq -- "未找到匹配的真实 Lean/Lake" "$2/shim.err"
    ' fm-test "$linux_script" "$temp"

    "$shell" -c '
        unset FM_TMPDIR
        export FM_TOOLCHAIN_PREFIX="$2/toolchain" FM_FORBID_PATHS="$2/toolchain" TMPDIR="$2/forbid-tmp"
        rc=0; source "$1" >/dev/null 2>"$2/forbid.err" || rc=$?
        [ "$rc" = 1 ] && grep -Fq -- "FM_TOOLCHAIN_PREFIX" "$2/forbid.err"
    ' fm-test "$linux_script" "$temp"

    "$shell" -c '
        unset FM_TMPDIR
        export FM_TOOLCHAIN_PREFIX="$3/inside-tc" TMPDIR="$2/inside-tmp"
        rc=0; source "$1" >/dev/null 2>"$2/inside.err" || rc=$?
        [ "$rc" = 1 ] && grep -Fq -- "FM_TOOLCHAIN_PREFIX" "$2/inside.err"
    ' fm-test "$linux_script" "$temp" "$project"
    printf 'PASS %s %s：ELAN_HOME、PATH 搜索、Elan shim 拦截、FM_FORBID_PATHS 与仓库内自排除。\n' "$platform" "$shell"
done

# 畸形 lean-toolchain（错前缀、多行、NUL 字节）拒绝且不改环境。
bad_tc_proj=$temp/bad-tc-proj
mkdir -p "$bad_tc_proj/scripts" "$bad_tc_proj/formal_math"
cp "$linux_script" "$bad_tc_proj/scripts/fm_env.sh"
for kind in bad-prefix multiline nul; do
    case $kind in
        bad-prefix) printf 'nightly-2026-01-01\n' > "$bad_tc_proj/formal_math/lean-toolchain" ;;
        multiline) printf 'leanprover/lean4:v4.36.0\nextra\n' > "$bad_tc_proj/formal_math/lean-toolchain" ;;
        nul) printf 'leanprover/lean4:v4.36.0\0' > "$bad_tc_proj/formal_math/lean-toolchain" ;;
    esac
    fail_without_env_changes "$bad_tc_proj/scripts/fm_env.sh" 'lean-toolchain 必须是'
done
printf 'PASS %s：拒绝畸形 lean-toolchain（错前缀、多行、NUL）。\n' "$platform"

# Linux 无 HOME 时回退到 /tmp/fm-tmp-<uid> 私有 0700 目录。
if [[ $platform == Linux && $permissions_available == 1 ]]; then
    "${permissions_runner[@]}" -eu -c '
        unset HOME XDG_CACHE_HOME FM_TMPDIR TMPDIR
        export FM_TOOLCHAIN_PREFIX=$1 FM_TEST_WORKSPACE="$2/no-ws"
        expected="/tmp/fm-tmp-$(id -u)"
        existed=0
        [[ -e $expected ]] && existed=1
        source "$3" >/dev/null
        [[ $TMPDIR == "$expected" && ! -L $TMPDIR && -d $TMPDIR && -O $TMPDIR ]]
        mode=$(/usr/bin/stat -c %a "$TMPDIR")
        [[ $mode == 700 ]]
        [[ $existed == 1 ]] || rmdir -- "$expected"
        printf "PASS Linux：无 HOME 回退私有 /tmp/fm-tmp-<uid>（mode=%s，uid=%s）。\n" "$mode" "$(id -u)"
    ' fm-test "$FM_TOOLCHAIN_PREFIX" "$permissions" "$linux_script"
fi
