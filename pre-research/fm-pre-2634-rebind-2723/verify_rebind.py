#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

REPO = "/var/tmp/fm-pre-2634-rebind-2723/repo"
VERIFIED_HEAD = "f7bc66285fad46a1ba6d31d5fb56449ed2c084f4"
VERIFIED_BASE = "6fd8e944a2048893c5fcc6058b3117702352b7b1"
VERIFIED_PATCH_ID = "b9a205bd63ebbf0db37648e1338872c1d0cdaab3"
NEW_BASE = "091ae68fa907c77d3bdc802e00765bd58bfc0bfb"
NEW_HEAD = "424c8be18cb40e472d97c055ff43427ba0881c70"
EXPECTED_NEW_PATCH_ID = "ff9b544c1deeb35d96ec7b351754ece95730ea10"

LIVE_TRADING_PATTERNS = [
    r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$",
    r"^rust/src/(economic_session|trading|funding_record)/",
    r"^rust/src/funding_record\.rs$",
    r"^trading_system/(live|execution)/",
    r"^trading_system/config/broker_config\.py$",
    r"^src/newchan/trading/",
    r"^tws_margin_check\.py$",
    r"^analysis/buy_28316_warrant\.py$",
]

SECRET_PATTERNS = [
    r"\.(pem|key|p12|pfx|p8)$",
    r"(^|/)\.env(\.[^/]*)?$",
    r"(^|/)\.(envrc|netrc|npmrc|pypirc)$",
    r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$",
    r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
]


def run_git(args, input_bytes=None):
    cmd = ["git", "--no-pager", "-C", REPO] + args
    proc = subprocess.run(cmd, input=input_bytes, capture_output=True)
    return {
        "cmd": " ".join(cmd),
        "rc": proc.returncode,
        "stdout": proc.stdout,
        "stderr": proc.stderr,
    }


def parse_diff_added_removed(diff_bytes):
    added = []
    removed = []
    for line in diff_bytes.decode("utf-8").splitlines():
        if line.startswith("+++") or line.startswith("---"):
            continue
        if line.startswith("+"):
            added.append(line[1:])
        elif line.startswith("-"):
            removed.append(line[1:])
    return added, removed


def parse_raw_z_paths(raw_bytes):
    parts = raw_bytes.split(b"\x00")
    paths = []
    i = 0
    while i < len(parts):
        if not parts[i]:
            i += 1
            continue
        if i + 1 < len(parts):
            paths.append(parts[i + 1].decode("utf-8"))
        i += 2
    return paths


def main():
    report = {
        "checks": {},
        "observations": [],
        "blockers": [],
    }

    # --- Check 1: Lineage ---
    pairs = [
        ("verified_base_anc_verified_head", VERIFIED_BASE, VERIFIED_HEAD),
        ("verified_head_anc_new_head", VERIFIED_HEAD, NEW_HEAD),
        ("new_base_anc_new_head", NEW_BASE, NEW_HEAD),
        ("verified_base_anc_new_base", VERIFIED_BASE, NEW_BASE),
    ]
    c1_results = {}
    c1_ok = True
    for key, a, b in pairs:
        res = run_git(["merge-base", "--is-ancestor", a, b])
        c1_results[key] = {"cmd": res["cmd"], "rc": res["rc"]}
        if res["rc"] != 0:
            c1_ok = False

    ls_remote = run_git(["ls-remote", "origin", "refs/heads/main"])
    remote_main = ""
    if ls_remote["rc"] == 0 and ls_remote["stdout"].strip():
        remote_main = ls_remote["stdout"].decode("utf-8").strip().split()[0]
    else:
        c1_ok = False
    c1_results["ls_remote_main"] = {
        "cmd": ls_remote["cmd"],
        "rc": ls_remote["rc"],
        "remote_main": remote_main,
    }

    if remote_main:
        # Ensure remote_main is present locally
        have_rm = run_git(["cat-file", "-e", f"{remote_main}^{{commit}}"])
        if have_rm["rc"] != 0:
            run_git(["fetch", "origin", remote_main])
        anc_rm = run_git(["merge-base", "--is-ancestor", NEW_BASE, remote_main])
        c1_results["new_base_anc_remote_main"] = {
            "cmd": anc_rm["cmd"],
            "rc": anc_rm["rc"],
        }
        if anc_rm["rc"] != 0:
            c1_ok = False
        if remote_main != NEW_BASE:
            report["observations"].append(
                f"远端 main 已前进至 {remote_main}（new_base {NEW_BASE} 仍是其祖先）"
            )
    else:
        c1_ok = False

    pr_head_res = run_git(["rev-parse", "origin/pr-2723"])
    pr_head_sha = pr_head_res["stdout"].decode("utf-8").strip()
    c1_results["pr_head_sha"] = pr_head_sha
    if pr_head_sha != NEW_HEAD:
        report["observations"].append(
            f"PR 2723 远端 head 为 {pr_head_sha}，与任务书 new_head {NEW_HEAD} 不同"
        )

    report["checks"]["1_lineage"] = {"pass": c1_ok, "details": c1_results}
    if not c1_ok:
        report["blockers"].append("1_lineage")

    # --- Check 2: PR byte identity ---
    no_new = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD])
    no_ver = run_git(["diff", "--name-only", VERIFIED_BASE, VERIFIED_HEAD])
    name_only_eq = (
        no_new["rc"] == 0
        and no_ver["rc"] == 0
        and no_new["stdout"] == no_ver["stdout"]
    )

    raw_new = run_git(
        [
            "diff",
            "--raw",
            "--no-renames",
            "--no-abbrev",
            NEW_BASE,
            NEW_HEAD,
            "--",
            ".",
            ":!formal_lab/ledger.jsonl",
        ]
    )
    raw_ver = run_git(
        [
            "diff",
            "--raw",
            "--no-renames",
            "--no-abbrev",
            VERIFIED_BASE,
            VERIFIED_HEAD,
            "--",
            ".",
            ":!formal_lab/ledger.jsonl",
        ]
    )
    raw_excl_eq = (
        raw_new["rc"] == 0
        and raw_ver["rc"] == 0
        and raw_new["stdout"] == raw_ver["stdout"]
    )

    ld_new = run_git(["diff", "--unified=0", NEW_BASE, NEW_HEAD, "--", "formal_lab/ledger.jsonl"])
    ld_ver = run_git(["diff", "--unified=0", VERIFIED_BASE, VERIFIED_HEAD, "--", "formal_lab/ledger.jsonl"])
    new_added, new_removed = parse_diff_added_removed(ld_new["stdout"])
    ver_added, ver_removed = parse_diff_added_removed(ld_ver["stdout"])
    ledger_diff_ok = (
        ld_new["rc"] == 0
        and ld_ver["rc"] == 0
        and len(new_removed) == 0
        and sorted(new_added) == sorted(ver_added)
    )

    # Patch IDs
    diff_new_full = run_git(["diff", NEW_BASE, NEW_HEAD])
    pid_new = subprocess.run(
        ["git", "patch-id", "--stable"],
        input=diff_new_full["stdout"],
        capture_output=True,
    )
    new_patch_id = pid_new.stdout.decode("utf-8").strip().split()[0] if pid_new.stdout else ""

    diff_ver_full = run_git(["diff", VERIFIED_BASE, VERIFIED_HEAD])
    pid_ver = subprocess.run(
        ["git", "patch-id", "--stable"],
        input=diff_ver_full["stdout"],
        capture_output=True,
    )
    ver_patch_id = pid_ver.stdout.decode("utf-8").strip().split()[0] if pid_ver.stdout else ""

    c2_ok = name_only_eq and raw_excl_eq and ledger_diff_ok
    report["checks"]["2_pr_bytes"] = {
        "pass": c2_ok,
        "details": {
            "name_only_eq": name_only_eq,
            "name_only_files": no_new["stdout"].decode("utf-8").splitlines(),
            "name_only_rc": [no_new["rc"], no_ver["rc"]],
            "raw_excl_ledger_eq": raw_excl_eq,
            "raw_excl_ledger_rc": [raw_new["rc"], raw_ver["rc"]],
            "ledger_new_removed_count": len(new_removed),
            "ledger_new_added_count": len(new_added),
            "ledger_ver_removed_count": len(ver_removed),
            "ledger_ver_added_count": len(ver_added),
            "ledger_added_sorted_eq": sorted(new_added) == sorted(ver_added),
            "new_patch_id": new_patch_id,
            "expected_new_patch_id": EXPECTED_NEW_PATCH_ID,
            "ver_patch_id": ver_patch_id,
            "expected_ver_patch_id": VERIFIED_PATCH_ID,
        },
    }
    if not c2_ok:
        report["blockers"].append("2_pr_bytes")

    # --- Check 3: Unwanted formal changes in base advance ---
    c3_diff = run_git(
        [
            "diff",
            "--name-only",
            VERIFIED_BASE,
            NEW_BASE,
            "--",
            "formal_math",
            "scripts",
            ".github/workflows/formal-lab.yml",
            ".github/workflows/formal-math.yml",
        ]
    )
    c3_diff_files = [x for x in c3_diff["stdout"].decode("utf-8").splitlines() if x]
    c3_diff_empty = c3_diff["rc"] == 0 and len(c3_diff_files) == 0

    c3_log = run_git(
        ["log", "--format=%H", f"{VERIFIED_BASE}..{NEW_BASE}", "--", "formal_lab"]
    )
    c3_log_commits = [x for x in c3_log["stdout"].decode("utf-8").splitlines() if x]
    c3_log_exact = c3_log["rc"] == 0 and c3_log_commits == [NEW_BASE]

    fm_new = run_git(["rev-parse", f"{NEW_HEAD}:formal_math"])
    fm_ver = run_git(["rev-parse", f"{VERIFIED_HEAD}:formal_math"])
    fm_new_tree = fm_new["stdout"].decode("utf-8").strip()
    fm_ver_tree = fm_ver["stdout"].decode("utf-8").strip()
    c3_tree_eq = fm_new["rc"] == 0 and fm_ver["rc"] == 0 and fm_new_tree == fm_ver_tree

    c3_ok = c3_diff_empty and c3_log_exact and c3_tree_eq
    report["checks"]["3_formal_advance"] = {
        "pass": c3_ok,
        "details": {
            "diff_rc": c3_diff["rc"],
            "diff_files": c3_diff_files,
            "log_rc": c3_log["rc"],
            "log_commits": c3_log_commits,
            "fm_new_rc": fm_new["rc"],
            "fm_ver_rc": fm_ver["rc"],
            "fm_new_tree": fm_new_tree,
            "fm_ver_tree": fm_ver_tree,
            "fm_tree_eq": c3_tree_eq,
        },
    }
    if not c3_ok:
        report["blockers"].append("3_formal_advance")

    # --- Check 4: Ledger merge validity ---
    base_ledger_res = run_git(["show", f"{NEW_BASE}:formal_lab/ledger.jsonl"])
    head_ledger_res = run_git(["show", f"{NEW_HEAD}:formal_lab/ledger.jsonl"])
    base_lines = base_ledger_res["stdout"].decode("utf-8").splitlines()
    head_lines = head_ledger_res["stdout"].decode("utf-8").splitlines()

    line_count_ok = (len(head_lines) == len(base_lines) + 33) and (len(head_lines) == 560)

    json_valid = True
    names = []
    json_errors = []
    for idx, line in enumerate(head_lines, 1):
        try:
            obj = json.loads(line)
            if not isinstance(obj, dict) or not isinstance(obj.get("name"), str):
                json_valid = False
                json_errors.append(f"line {idx}: missing string name")
            else:
                names.append(obj["name"])
        except Exception as e:
            json_valid = False
            json_errors.append(f"line {idx}: {e}")

    strictly_sorted = json_valid and all(
        names[i] < names[i + 1] for i in range(len(names) - 1)
    )
    no_dups = len(names) == len(set(names))

    # Check base_lines is an exact subsequence of head_lines and collect remainder
    bi = 0
    remainder = []
    for line in head_lines:
        if bi < len(base_lines) and line == base_lines[bi]:
            bi += 1
        else:
            remainder.append(line)
    base_preserved_in_order = bi == len(base_lines)
    remainder_matches_ver_added = sorted(remainder) == sorted(ver_added) and len(remainder) == 33

    c4_ok = (
        base_ledger_res["rc"] == 0
        and head_ledger_res["rc"] == 0
        and line_count_ok
        and json_valid
        and strictly_sorted
        and no_dups
        and base_preserved_in_order
        and remainder_matches_ver_added
    )
    report["checks"]["4_ledger_merge"] = {
        "pass": c4_ok,
        "details": {
            "base_ledger_rc": base_ledger_res["rc"],
            "head_ledger_rc": head_ledger_res["rc"],
            "base_line_count": len(base_lines),
            "head_line_count": len(head_lines),
            "line_count_ok": line_count_ok,
            "json_valid": json_valid,
            "json_errors": json_errors[:10],
            "strictly_sorted": strictly_sorted,
            "no_dups": no_dups,
            "base_preserved_in_order": base_preserved_in_order,
            "remainder_count": len(remainder),
            "remainder_matches_ver_added": remainder_matches_ver_added,
        },
    }
    if not c4_ok:
        report["blockers"].append("4_ledger_merge")

    # --- Check 6: Human confirmation paths ---
    raw_z_advance = run_git(
        ["diff", "--raw", "-z", "--no-renames", "--no-abbrev", VERIFIED_BASE, NEW_BASE]
    )
    raw_z_pr = run_git(
        ["diff", "--raw", "-z", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD]
    )
    adv_paths = parse_raw_z_paths(raw_z_advance["stdout"])
    pr_paths = parse_raw_z_paths(raw_z_pr["stdout"])

    hits_live = []
    hits_secret = []
    for scope, paths in [("verified_base..new_base", adv_paths), ("new_base..new_head", pr_paths)]:
        for p in paths:
            for pat in LIVE_TRADING_PATTERNS:
                if re.search(pat, p):
                    hits_live.append({"scope": scope, "path": p, "pattern": pat})
            for pat in SECRET_PATTERNS:
                if re.search(pat, p, re.IGNORECASE):
                    hits_secret.append({"scope": scope, "path": p, "pattern": pat})

    c6_ok = (
        raw_z_advance["rc"] == 0
        and raw_z_pr["rc"] == 0
        and len(hits_live) == 0
        and len(hits_secret) == 0
    )
    report["checks"]["6_human_confirm_paths"] = {
        "pass": c6_ok,
        "details": {
            "advance_rc": raw_z_advance["rc"],
            "pr_rc": raw_z_pr["rc"],
            "advance_path_count": len(adv_paths),
            "pr_path_count": len(pr_paths),
            "hits_live": hits_live,
            "hits_secret": hits_secret,
            "advance_paths_sample": adv_paths[:50],
            "pr_paths": pr_paths,
        },
    }
    if not c6_ok:
        report["blockers"].append("6_human_confirm_paths")

    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0 if not report["blockers"] else 1


if __name__ == "__main__":
    sys.exit(main())
