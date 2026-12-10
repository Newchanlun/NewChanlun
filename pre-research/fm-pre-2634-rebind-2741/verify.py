from __future__ import annotations

import hashlib
import json
import re
import shlex
import subprocess
from collections import Counter
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-rebind-2741/repo")
OUT = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2741")
VERIFIED_BASE = "71b85f9ff3cfeaf26ff053a489f1ba4845c034c3"
VERIFIED_HEAD = "25821a7f31057af05658b9b25e12786717caf1c1"
NEW_BASE = "8616ec120110454ca9bb262dd1404949776b53d8"
NEW_HEAD = "cb04557d2b90f31fbae77be87ceda34666fb91a3"
EXPECTED_FORMAL_LAB_COMMITS = {
    "1dc6713610aad0afd611dc88a90defd18c2372b2",
    "40c5bb24a196d9af407740481f090f3783362a25",
}

log_lines: list[str] = []
summary: dict[str, object] = {}
blockers: dict[str, list[str]] = {str(i): [] for i in (1, 2, 3, 4, 6)}


def log(message: str = "") -> None:
    log_lines.append(message)


def command_text(args: list[str]) -> str:
    return " ".join(shlex.quote(arg) for arg in args)


def run(args: list[str], output_name: str | None = None) -> tuple[subprocess.CompletedProcess[bytes], bytes]:
    log(f"$ {command_text(args)}")
    result = subprocess.run(args, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    log(f"退出码：{result.returncode}")
    if output_name:
        (OUT / output_name).write_bytes(result.stdout)
        log(f"标准输出已保存：{output_name}，{len(result.stdout)} 字节")
    elif result.stdout:
        log("标准输出：")
        log(result.stdout.decode("utf-8", errors="replace").replace("\0", "\\0").rstrip("\n"))
    if result.stderr:
        log("标准错误：")
        log(result.stderr.decode("utf-8", errors="replace").replace("\0", "\\0").rstrip("\n"))
    log()
    return result, result.stdout


def diff_patch_id(base: str, head: str, label: str) -> str:
    diff_args = ["git", "--no-pager", "diff", base, head]
    log(f"$ {command_text(diff_args)} | git patch-id --stable")
    diff_result = subprocess.run(diff_args, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    log(f"git diff 退出码：{diff_result.returncode}")
    if diff_result.stderr:
        log(diff_result.stderr.decode("utf-8", errors="replace").rstrip("\n"))
    patch_result = subprocess.run(
        ["git", "patch-id", "--stable"],
        cwd=REPO,
        input=diff_result.stdout,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    log(f"git patch-id 退出码：{patch_result.returncode}")
    output = patch_result.stdout.decode("utf-8", errors="replace").strip()
    log(f"标准输出：{output}")
    if patch_result.stderr:
        log(patch_result.stderr.decode("utf-8", errors="replace").rstrip("\n"))
    log()
    (OUT / f"patch-id-{label}.txt").write_text(output + "\n", encoding="utf-8")
    return output.split()[0] if output else ""


def added_and_removed_lines(diff: bytes) -> tuple[list[bytes], list[bytes]]:
    added: list[bytes] = []
    removed: list[bytes] = []
    for line in diff.splitlines():
        if line.startswith(b"+++") or line.startswith(b"---"):
            continue
        if line.startswith(b"+"):
            added.append(line[1:])
        elif line.startswith(b"-"):
            removed.append(line[1:])
    return added, removed


def changed_paths(base: str, head: str) -> list[str]:
    args = ["git", "--no-pager", "diff", "--raw", "-z", "--no-renames", "--no-abbrev", base, head]
    result, data = run(args)
    paths: list[str] = []
    if result.returncode == 0:
        entries = data.split(b"\0")
        index = 0
        while index < len(entries):
            metadata = entries[index]
            if not metadata:
                index += 1
                continue
            if not metadata.startswith(b":") or index + 1 >= len(entries):
                raise ValueError("无法解析 git diff --raw -z 输出")
            paths.append(entries[index + 1].decode("utf-8", errors="surrogateescape"))
            index += 2
    return paths


log("PR #2741 非作者重绑定机械核验")
log(f"仓库：{REPO}")
log()
for key, value in (
    ("verified_base", VERIFIED_BASE),
    ("verified_head", VERIFIED_HEAD),
    ("new_base", NEW_BASE),
    ("new_head", NEW_HEAD),
):
    log(f"{key}={value}")
log()

log("== 第 1 项：谱系 ==")
ancestor_pairs = [
    (VERIFIED_BASE, VERIFIED_HEAD),
    (VERIFIED_HEAD, NEW_HEAD),
    (NEW_BASE, NEW_HEAD),
    (VERIFIED_BASE, NEW_BASE),
]
ancestor_results: dict[str, int] = {}
for ancestor, descendant in ancestor_pairs:
    result, _ = run(["git", "merge-base", "--is-ancestor", ancestor, descendant])
    key = f"{ancestor} -> {descendant}"
    ancestor_results[key] = result.returncode
    if result.returncode != 0:
        blockers["1"].append(f"祖先检查失败：{key}，退出码 {result.returncode}")
remote_result, remote_output = run(["git", "ls-remote", "origin", "refs/heads/main"])
current_main = ""
if remote_result.returncode == 0 and remote_output.split():
    current_main = remote_output.split()[0].decode("ascii")
    summary["current_main"] = current_main
    object_check, _ = run(["git", "cat-file", "-e", f"{current_main}^{{commit}}"])
    if object_check.returncode != 0:
        run(["git", "fetch", "--filter=blob:none", "origin", current_main])
    remote_ancestor, _ = run(["git", "merge-base", "--is-ancestor", NEW_BASE, current_main])
    ancestor_results[f"{NEW_BASE} -> {current_main}"] = remote_ancestor.returncode
    if remote_ancestor.returncode != 0:
        blockers["1"].append(f"new_base 不是当前 origin/main 的祖先：{current_main}")
else:
    blockers["1"].append("git ls-remote origin refs/heads/main 未能读到提交")
summary["ancestor_exit_codes"] = ancestor_results

log("== 第 2 项：PR 本身的字节 ==")
verified_names_result, verified_names = run(
    ["git", "--no-pager", "diff", "--name-only", VERIFIED_BASE, VERIFIED_HEAD],
    "names-verified.txt",
)
new_names_result, new_names = run(
    ["git", "--no-pager", "diff", "--name-only", NEW_BASE, NEW_HEAD],
    "names-new.txt",
)
names_equal = (
    verified_names_result.returncode == 0
    and new_names_result.returncode == 0
    and verified_names == new_names
)
summary["name_lists_equal"] = names_equal
if not names_equal:
    blockers["2"].append("两段 diff --name-only 不相同")

verified_raw_result, verified_raw = run(
    [
        "git", "--no-pager", "diff", "--raw", "--no-renames", "--no-abbrev",
        VERIFIED_BASE, VERIFIED_HEAD, "--", ".", ":!formal_lab/ledger.jsonl",
    ],
    "raw-verified-excluding-ledger.txt",
)
new_raw_result, new_raw = run(
    [
        "git", "--no-pager", "diff", "--raw", "--no-renames", "--no-abbrev",
        NEW_BASE, NEW_HEAD, "--", ".", ":!formal_lab/ledger.jsonl",
    ],
    "raw-new-excluding-ledger.txt",
)
raw_equal = (
    verified_raw_result.returncode == 0
    and new_raw_result.returncode == 0
    and verified_raw == new_raw
)
summary["raw_excluding_ledger_equal"] = raw_equal
summary["raw_verified_sha256"] = hashlib.sha256(verified_raw).hexdigest()
summary["raw_new_sha256"] = hashlib.sha256(new_raw).hexdigest()
if not raw_equal:
    blockers["2"].append("排除台账后的 diff --raw 不逐字节相同")

verified_ledger_diff_result, verified_ledger_diff = run(
    [
        "git", "--no-pager", "diff", "--no-renames", "--no-abbrev", "--unified=0",
        VERIFIED_BASE, VERIFIED_HEAD, "--", "formal_lab/ledger.jsonl",
    ],
    "ledger-diff-verified.patch",
)
new_ledger_diff_result, new_ledger_diff = run(
    [
        "git", "--no-pager", "diff", "--no-renames", "--no-abbrev", "--unified=0",
        NEW_BASE, NEW_HEAD, "--", "formal_lab/ledger.jsonl",
    ],
    "ledger-diff-new.patch",
)
verified_added, verified_removed = added_and_removed_lines(verified_ledger_diff)
new_added, new_removed = added_and_removed_lines(new_ledger_diff)
(OUT / "ledger-added-verified-sorted.jsonl").write_bytes(b"\n".join(sorted(verified_added)) + b"\n")
(OUT / "ledger-added-new-sorted.jsonl").write_bytes(b"\n".join(sorted(new_added)) + b"\n")
additions_equal = sorted(verified_added) == sorted(new_added)
summary["verified_ledger_added_count"] = len(verified_added)
summary["verified_ledger_removed_count"] = len(verified_removed)
summary["new_ledger_added_count"] = len(new_added)
summary["new_ledger_removed_count"] = len(new_removed)
summary["ledger_sorted_additions_equal"] = additions_equal
if new_removed:
    blockers["2"].append(f"新台账差分含 {len(new_removed)} 条删除行")
if not additions_equal:
    blockers["2"].append("台账新增行排序后不逐字节相同")
if verified_ledger_diff_result.returncode != 0 or new_ledger_diff_result.returncode != 0:
    blockers["2"].append("台账差分命令退出非 0")

log(f"已验收台账新增 {len(verified_added)} 行，删除 {len(verified_removed)} 行")
log(f"新头台账新增 {len(new_added)} 行，删除 {len(new_removed)} 行")
log(f"排序后新增行逐字节相同：{additions_equal}")
log()
summary["verified_patch_id"] = diff_patch_id(VERIFIED_BASE, VERIFIED_HEAD, "verified")
summary["new_patch_id"] = diff_patch_id(NEW_BASE, NEW_HEAD, "new")

log("== 第 3 项：追平引入的形式化改动 ==")
scripts_result, scripts_output = run(
    [
        "git", "--no-pager", "diff", "--name-only", VERIFIED_BASE, NEW_BASE,
        "--", "scripts", ".github/workflows/formal-lab.yml", ".github/workflows/formal-math.yml",
    ],
    "formal-infrastructure-diff.txt",
)
if scripts_result.returncode != 0 or scripts_output:
    blockers["3"].append("scripts 或两个形式化工作流在追平区间发生变化")
formal_math_result, formal_math_output = run(
    [
        "git", "--no-pager", "diff", "--name-only", "--diff-filter=MDRT",
        VERIFIED_BASE, NEW_BASE, "--", "formal_math",
    ],
    "formal-math-modified-deleted-renamed-typechanged.txt",
)
if formal_math_result.returncode != 0 or formal_math_output:
    blockers["3"].append("formal_math 存在非新增改动")
formal_lab_log_result, formal_lab_log_output = run(
    ["git", "--no-pager", "log", "--format=%H", f"{VERIFIED_BASE}..{NEW_BASE}", "--", "formal_lab"],
    "formal-lab-mainline-commits.txt",
)
formal_lab_commits = formal_lab_log_output.decode("ascii", errors="replace").splitlines()
summary["formal_lab_mainline_commits"] = formal_lab_commits
if (
    formal_lab_log_result.returncode != 0
    or len(formal_lab_commits) != 2
    or set(formal_lab_commits) != EXPECTED_FORMAL_LAB_COMMITS
):
    blockers["3"].append("formal_lab 区间提交不恰为 #2728 与 #2740 的 squash 提交")

log("== 第 4 项：台账合并 ==")
base_show_result, base_ledger = run(
    ["git", "--no-pager", "show", f"{NEW_BASE}:formal_lab/ledger.jsonl"],
    "ledger-new-base.jsonl",
)
head_show_result, head_ledger = run(
    ["git", "--no-pager", "show", f"{NEW_HEAD}:formal_lab/ledger.jsonl"],
    "ledger-new-head.jsonl",
)
base_lines = base_ledger.splitlines()
head_lines = head_ledger.splitlines()
summary["new_base_ledger_lines"] = len(base_lines)
summary["new_head_ledger_lines"] = len(head_lines)
line_count_ok = len(base_lines) + 41 == len(head_lines) == 882
summary["ledger_line_count_ok"] = line_count_ok
if not line_count_ok:
    blockers["4"].append(f"台账行数不符：base {len(base_lines)}，head {len(head_lines)}")

json_ok = base_show_result.returncode == 0 and head_show_result.returncode == 0
names: list[str] = []
json_errors: list[str] = []
for index, line in enumerate(head_lines, start=1):
    try:
        entry = json.loads(line.decode("utf-8"))
        name = entry["name"]
        if not isinstance(name, str):
            raise TypeError("name 不是字符串")
        names.append(name)
    except Exception as exc:
        json_ok = False
        json_errors.append(f"第 {index} 行：{exc}")
summary["ledger_every_line_valid_json"] = json_ok
summary["ledger_json_errors"] = json_errors
if not json_ok:
    blockers["4"].append("新头台账不是每行都为含字符串 name 的合法 JSON")

strictly_ascending = len(names) == len(head_lines) and all(a < b for a, b in zip(names, names[1:]))
summary["ledger_names_strictly_ascending"] = strictly_ascending
summary["ledger_duplicate_names"] = sorted(name for name, count in Counter(names).items() if count > 1)
if not strictly_ascending:
    blockers["4"].append("新头台账 name 未严格升序或存在重名")

base_position = 0
remaining: list[bytes] = []
for line in head_lines:
    if base_position < len(base_lines) and line == base_lines[base_position]:
        base_position += 1
    else:
        remaining.append(line)
base_subsequence_ok = base_position == len(base_lines)
extras_match = Counter(remaining) == Counter(verified_added) and len(remaining) == 41
summary["new_base_ledger_is_ordered_subsequence"] = base_subsequence_ok
summary["ledger_remaining_lines_match_verified_additions"] = extras_match
summary["ledger_remaining_count"] = len(remaining)
if not base_subsequence_ok:
    blockers["4"].append("new_base 台账行未全部原样按相对次序保留")
if not extras_match:
    blockers["4"].append("台账其余行不恰为已验收版本的 41 条新增行")

log(f"行数条件：{line_count_ok}")
log(f"逐行 JSON 条件：{json_ok}")
log(f"name 严格升序：{strictly_ascending}")
log(f"基线台账原样保序：{base_subsequence_ok}")
log(f"其余行恰为已验收新增行：{extras_match}")
log()

log("== 第 6 项：人工确认路径 ==")
live_patterns = [
    r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$",
    r"^rust/src/(economic_session|trading|funding_record)/",
    r"^rust/src/funding_record\.rs$",
    r"^trading_system/(live|execution)/",
    r"^trading_system/config/broker_config\.py$",
    r"^src/newchan/trading/",
    r"^tws_margin_check\.py$",
    r"^analysis/buy_28316_warrant\.py$",
]
secret_patterns = [
    r"\.(pem|key|p12|pfx|p8)$",
    r"(^|/)\.env(\.[^/]*)?$",
    r"(^|/)\.(envrc|netrc|npmrc|pypirc)$",
    r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$",
    r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
]
live_regex = [re.compile(pattern) for pattern in live_patterns]
secret_regex = [re.compile(pattern, re.IGNORECASE) for pattern in secret_patterns]
all_paths: dict[str, list[str]] = {}
hits: dict[str, list[str]] = {"live": [], "secret": []}
for label, base, head in (
    ("mainline", VERIFIED_BASE, NEW_BASE),
    ("rebased_pr", NEW_BASE, NEW_HEAD),
):
    paths = changed_paths(base, head)
    all_paths[label] = paths
    (OUT / f"high-risk-input-paths-{label}.txt").write_text(
        "".join(path + "\n" for path in paths), encoding="utf-8", errors="surrogateescape"
    )
    for path in paths:
        if any(regex.search(path) for regex in live_regex):
            hits["live"].append(path)
        if any(regex.search(path) for regex in secret_regex):
            hits["secret"].append(path)
summary["high_risk_path_counts"] = {key: len(value) for key, value in all_paths.items()}
summary["high_risk_hits"] = hits
if hits["live"] or hits["secret"]:
    blockers["6"].append(f"命中人工确认路径：{hits}")

summary["local_blockers"] = blockers
summary["local_pass"] = not any(blockers.values())
(OUT / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
(OUT / "verify.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
print(json.dumps({
    "local_pass": summary["local_pass"],
    "blockers": blockers,
    "current_main": current_main,
    "new_patch_id": summary["new_patch_id"],
    "verified_patch_id": summary["verified_patch_id"],
}, ensure_ascii=False, indent=2))
