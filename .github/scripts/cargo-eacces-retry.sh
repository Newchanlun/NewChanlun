#!/usr/bin/env bash
set -uo pipefail
# #1875：Boat 上偶发「刚编出的 build-script 执行被拒」（execve EACCES，cargo 报 never executed；3 次 / 约 800 作业，
#   3 台不同机器，与目录、挂载无关，见 /Volumes/AgentStorage/restart-20261107/slim/boat-eacces-report.md）。
# 用法：cargo-eacces-retry.sh <命令> [参数…]   原样执行命令（stdout+stderr 合并输出），返回其退出码。
#   只有退出码非 0 且输出命中下面两种 Boat 偶发特征之一时，才把同一命令重跑一次，并打一行 ::warning（原因、主机名、路径）；
#   其余失败原样返回、不重试：
#   - EACCES：同时含「Permission denied (os error 13)」与「could not execute process `…/build-script-build` (never executed)」；
#   - EXDEV：rustc 写编译产物时报 Invalid cross-device link (os error 18)（同目录内 rename；只认 rustc 这两句，测试本身报
#     EXDEV 不重试）：写 rlib「failed to rename archive file: …」（run 42650813920）、写 rmeta
#     「failed to write <target>/….rmeta: …」（run 42783917530）。
#   重跑的是整条命令：被包的是多阶段脚本（如 test-feature-delta.sh）时，EACCES 之前已跑完的阶段会再跑一遍，
#   只多花时间、结论不变（cargo 与测试是幂等的）。需要只看最后一次输出的调用方，以下面这行 ::warning 为分界。
if (( $# == 0 )); then echo "usage: $0 <command> [arg ...]" >&2; exit 64; fi
# 终端里手动跑（runbook）时不截获输出：保留 TTY 的进度条与颜色，也不需要 Boat 偶发重试。
if [[ -t 1 || -t 2 ]]; then exec "$@"; fi
# 截获输出用的临时文件建不出来（TMPDIR 不存在、只读、inode 用尽）时，退化为直接执行、不重试；
#   绝不因为本脚本自身失败而让命令不执行或把结论改成成功（#2025 独审）。
log="$(mktemp 2>/dev/null)" || exec "$@"
trap 'rm -f "$log"' EXIT
run() { "$@" 2>&1 | tee "$log"; return "${PIPESTATUS[0]}"; }
run "$@"; status=$?
cause=; denied_path=
if (( status != 0 )); then
  if grep -q 'Permission denied (os error 13)' "$log" \
      && grep -Eq 'could not execute process `[^`]*/build-script-build` \(never executed\)' "$log"; then
    denied_path="$(grep -Eo 'could not execute process `[^`]*/build-script-build`' "$log" | head -n 1 | sed -E 's/^could not execute process `(.*)`$/\1/')"
    cause="EACCES could not execute process \`${denied_path}\`"
  elif grep -Eq 'failed to rename archive file: Invalid cross-device link \(os error 18\)|failed to write [^ ]+\.rmeta: Invalid cross-device link \(os error 18\)' "$log"; then
    cause="EXDEV $(grep -Eo 'failed to build archive at `[^`]*`|failed to write [^ ]+\.rmeta' "$log" | head -n 1)"
  fi
fi
# EACCES 时先记下被拒文件与所在挂载的现场再重试（#1875：同机原地重试也失败过两次，给 Boat 反馈用具体证据）。
#   只读：不执行被拒的 build script（执行权限看 stat 的权限位与 findmnt 的 noexec 等挂载选项）。每条 timeout -k 1 5
#   （卡在不可中断 IO 的进程仍可能拖住，属已知残余），出错全部忽略，不改变命令结论与重试次数。
eacces_diag() {
  local path=$1 dir
  dir="$(dirname -- "$path")"
  echo "::group::Boat EACCES diagnostics ${path}"
  for c in "ls -l --full-time" "stat" "lsattr" "getfattr -d -m -" "fuser -v"; do
    echo "\$ $c"; timeout -k 1 5 $c -- "$path" 2>&1 | head -n 20
  done
  echo "\$ ls -ld; findmnt -T"; timeout -k 1 5 ls -ld --full-time -- "$dir" 2>&1; timeout -k 1 5 findmnt -T "$dir" 2>&1
  echo "\$ id"; id
  echo "\$ dmesg（只取权限拒绝相关行）"
  timeout -k 1 5 sudo -n dmesg 2>/dev/null | grep -Ei 'denied|apparmor|selinux|audit|exec|lsm|EACCES' | tail -n 20
  echo "::endgroup::"
}
if [[ "$cause" == EACCES* && -n "$denied_path" ]]; then
  eacces_diag "$denied_path" || true
fi
if [[ -n "$cause" ]]; then
  # 标记行格式是调用方的分界依据（run-1488-delta-ci.py RETRY_MARKER），改动须同步。
  echo "::warning title=Boat transient cargo error retry::cause=${cause} host=$(hostname)"
  # EACCES 在同一文件上是粘的：原地重跑时 cargo 认为构建脚本已是新的，只会再执行同一个被拒的文件（run 42774135845
  #   同机同路径连拒 4 次）。重跑前删掉被拒的 build-script-build 及同目录的 build_script_build-*（前者是后者的硬链接，
  #   cargo 只看后者判新旧，只删前者会把同一 inode 链回来），cargo 判输出缺失、重编出新文件。只多一次构建脚本编译，结论不变。
  #   删除范围（#2066 两轮独审加固）：只在归属无歧义时删，否则一律不删、照旧原地重跑。
  #   - 输出里没有 NUL 字节（否则 grep 会按二进制截断计数，与 awk 看到的行不一致；#2066 复审 2），计数与解析都按 C 区域逐字节；
  #   - 整份输出里「never executed」与「could not execute process」各恰好出现一次（交错的多段报错、或路径文本里用反引号
  #     或换行嵌着另一段报错，都会多出一次：真实报错行本身必含后者，伪造的整行也必含后者）；
  #   - 那一行整行就是 `could not execute process \`<路径>\` (never executed)`，路径只含 [A-Za-z0-9_./-]；
  #   - 其后的非空行依次恰为「Caused by:」与「Permission denied (os error 13)」；
  #   - 路径形如 <target 根>/…/build/<crate>-<16 位 hash>/build-script-build，target 根取 CARGO_TARGET_DIR（缺省 ./target）
  #     的真实路径；crate 目录的真实路径须与字面路径逐字相同（任何一级是符号链接都不删）。
  if [[ "$cause" == EACCES* ]]; then
    bad=
    if [[ "$(LC_ALL=C tr -cd '\000' <"$log" | wc -c)" -eq 0 \
        && "$(LC_ALL=C grep -a -o 'never executed' "$log" | wc -l)" -eq 1 \
        && "$(LC_ALL=C grep -a -o 'could not execute process' "$log" | wc -l)" -eq 1 ]]; then
      bad=$(LC_ALL=C awk '
        state == 0 && /^[[:space:]]*could not execute process `[A-Za-z0-9_.\/-]+` \(never executed\)$/ {
          p = $0; sub(/^[[:space:]]*could not execute process `/, "", p); sub(/` \(never executed\)$/, "", p); state = 1; next
        }
        state == 0 || /^[[:space:]]*$/ { next }
        state == 1 { state = ($0 ~ /^[[:space:]]*Caused by:$/) ? 2 : -1; next }
        state == 2 { if ($0 ~ /^[[:space:]]*Permission denied \(os error 13\)$/) print p; state = -1; next }
      ' "$log")
    fi
    target_root="$(realpath -e -- "${CARGO_TARGET_DIR:-target}" 2>/dev/null)" || target_root=
    removed=0
    while IFS= read -r f; do
      [[ -n "$f" && -n "$target_root" ]] || continue
      [[ "$f" == "$target_root"/* && "$f" =~ /build/[A-Za-z0-9_.-]+-[0-9a-f]{16}/build-script-build$ ]] || continue
      d="${f%/build-script-build}"
      [[ -d "$d" && "$(realpath -e -- "$d" 2>/dev/null)" == "$d" ]] || continue
      for g in "$f" "$d"/build_script_build-*; do
        if [[ -f "$g" && ! -L "$g" ]]; then rm -f -- "$g" && echo "removed rejected build script: $g" && removed=1; fi
      done
    done <<<"$bad"
    (( removed )) || echo "no rejected build script removed; retrying in place"
  fi
  run "$@"; status=$?
fi
exit "$status"
