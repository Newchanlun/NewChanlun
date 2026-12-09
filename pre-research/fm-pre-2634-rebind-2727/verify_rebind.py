#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

REPO_DIR = Path("/var/tmp/fm-pre-2634-rebind-2727/repo")

VERIFIED_HEAD = "57502f7374a9a86c577840a79b33a7b7c24d8c94"
VERIFIED_BASE = "6fd8e944a2048893c5fcc6058b3117702352b7b1"
VERIFIED_PATCH_ID = "86e1fb79aaab946849556a00952c5101947956c3"
NEW_BASE = "9e22483bcd9ee74b3d92558fb7123bb9df6b9727"
NEW_HEAD = "f3f4335d354c33be2bd18d054143282b58dabc6b"
EXPECTED_NEW_PATCH_ID = "186b699c3438c963a8c00deb55bb527b217fc012"

EXPECTED_FORMAL_LAB_COMMITS = {
    "091ae68fa907c77d3bdc802e00765bd58bfc0bfb",
    "a39ce54c533a148bcb4d9bf4053afd927cc5fbc3",
    "332aad854eddfc4e79bf2f9fc4427e20de81840d",
}

LIVE_TRADING_PATTERNS = [
    re.compile(r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$"),
    re.compile(r"^rust/src/(economic_session|trading|funding_record)/"),
    re.compile(r"^rust/src/funding_record\.rs$"),
    re.compile(r"^trading_system/(live|execution)/"),
    re.compile(r"^trading_system/config/broker_config\.py$"),
    re.compile(r"^src/newchan/trading/"),
    re.compile(r"^tws_margin_check\.py$"),
    re.compile(r"^analysis/buy_28316_warrant\.py$"),
]

SECRET_PATTERNS = [
    re.compile(r"\.(pem|key|p12|pfx|p8)$", re.IGNORECASE),
    re.compile(r"(^|/)\.env(\.[^/]*)?$", re.IGNORECASE),
    re.compile(r"(^|/)\.(envrc|netrc|npmrc|pypirc)$", re.IGNORECASE),
    re.compile(r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$", re.IGNORECASE),
    re.compile(r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$", re.IGNORECASE),
]


def run_git(args, text=True):
    cmd = ["git", "--no-pager", *args]
    res = subprocess.run(
        cmd,
        cwd=REPO_DIR,
        capture_output=True,
        text=text,
        check=False,
    )
    return res


def extract_diff_lines(base, head, path):
    res = run_git(["diff", "-U0", base, head, "--", path], text=True)
    if res.returncode != 0:
        raise RuntimeError(f"git diff failed: {res.stderr}")
    added = []
    deleted = []
    for line in res.stdout.splitlines():
        if line.startswith("+++ ") or line.startswith("--- ") or line.startswith("@@"):
            continue
        if line.startswith("+"):
            added.append(line[1:])
        elif line.startswith("-"):
            deleted.append(line[1:])
    return added, deleted


def parse_raw_z_paths(raw_bytes):
    parts = raw_bytes.split(b"\x00")
    paths = []
    # Format: :<oldmode> <newmode> <oldsha> <newsha> <status>\0<path>\0
    i = 0
    while i + 1 < len(parts):
        meta = parts[i]
        path = parts[i + 1]
        if meta.startswith(b":"):
            paths.append(path.decode("utf-8", errors="surrogateescape"))
        i += 2
    return paths


def compute_patch_id(base, head):
    diff_res = run_git(["diff", base, head], text=False)
    if diff_res.returncode != 0:
        raise RuntimeError("git diff failed for patch-id")
    pid_res = subprocess.run(
        ["git", "patch-id", "--stable"],
        cwd=REPO_DIR,
        input=diff_res.stdout,
        capture_output=True,
        check=False,
    )
    if pid_res.returncode != 0:
        raise RuntimeError("git patch-id failed")
    out = pid_res.stdout.decode("utf-8").strip()
    return out.split()[0] if out else ""


def main():
    report = {"items": {}, "observations": []}

    # --- Item 1: Lineage ---
    print("=== ITEM 1: LINEAGE ===")
    pairs = [
        ("verified_base -> verified_head", VERIFIED_BASE, VERIFIED_HEAD),
        ("verified_head -> new_head", VERIFIED_HEAD, NEW_HEAD),
        ("new_base -> new_head", NEW_BASE, NEW_HEAD),
        ("verified_base -> new_base", VERIFIED_BASE, NEW_BASE),
    ]
    item1_ok = True
    pair_results = {}
    for label, anc, desc in pairs:
        res = run_git(["merge-base", "--is-ancestor", anc, desc])
        pair_results[label] = res.returncode
        print(f"is-ancestor {label}: rc={res.returncode}")
        if res.returncode != 0:
            item1_ok = False

    ls_res = run_git(["ls-remote", "origin", "refs/heads/main"])
    remote_main = ls_res.stdout.strip().split()[0] if ls_res.returncode == 0 and ls_res.stdout.strip() else ""
    print(f"ls-remote origin refs/heads/main: rc={ls_res.returncode}, sha={remote_main}")
    if ls_res.returncode != 0 or not remote_main:
        item1_ok = False
        remote_anc_rc = -1
    else:
        if remote_main != NEW_BASE:
            fetch_res = run_git(["fetch", "origin", "main"])
            print(f"fetched origin main (main advanced): rc={fetch_res.returncode}")
            report["observations"].append(f"远端 main 已推进至 {remote_main}（领先 new_base {NEW_BASE}）")
        anc_main_res = run_git(["merge-base", "--is-ancestor", NEW_BASE, remote_main])
        remote_anc_rc = anc_main_res.returncode
        print(f"is-ancestor new_base -> remote_main: rc={remote_anc_rc}")
        if remote_anc_rc != 0:
            item1_ok = False

    report["items"]["1"] = {
        "pass": item1_ok,
        "pairs": pair_results,
        "remote_main": remote_main,
        "new_base_is_ancestor_of_remote_main_rc": remote_anc_rc,
    }

    # --- Item 2: PR byte identity ---
    print("\n=== ITEM 2: PR BYTE IDENTITY ===")
    names_old = run_git(["diff", "--name-only", VERIFIED_BASE, VERIFIED_HEAD])
    names_new = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD])
    names_match = (names_old.returncode == 0 and names_new.returncode == 0 and names_old.stdout == names_new.stdout)
    print(f"diff --name-only equal: {names_match} (rc_old={names_old.returncode}, rc_new={names_new.returncode})")
    print("changed files:\n" + names_new.stdout.strip())

    raw_old = run_git(
        ["diff", "--raw", "--no-renames", "--no-abbrev", VERIFIED_BASE, VERIFIED_HEAD, "--", ".", ":!formal_lab/ledger.jsonl"],
        text=False,
    )
    raw_new = run_git(
        ["diff", "--raw", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD, "--", ".", ":!formal_lab/ledger.jsonl"],
        text=False,
    )
    raw_match = (raw_old.returncode == 0 and raw_new.returncode == 0 and raw_old.stdout == raw_new.stdout)
    print(f"diff --raw (excl ledger) byte-equal: {raw_match} (rc_old={raw_old.returncode}, rc_new={raw_new.returncode})")

    old_added, old_deleted = extract_diff_lines(VERIFIED_BASE, VERIFIED_HEAD, "formal_lab/ledger.jsonl")
    new_added, new_deleted = extract_diff_lines(NEW_BASE, NEW_HEAD, "formal_lab/ledger.jsonl")
    print(f"verified ledger diff: +{len(old_added)} / -{len(old_deleted)}")
    print(f"new ledger diff:      +{len(new_added)} / -{len(new_deleted)}")
    added_sorted_equal = (sorted(old_added) == sorted(new_added))
    no_new_deleted = (len(new_deleted) == 0)
    print(f"new ledger diff has 0 deletions: {no_new_deleted}")
    print(f"sorted added lines byte-equal: {added_sorted_equal}")

    verified_pid = compute_patch_id(VERIFIED_BASE, VERIFIED_HEAD)
    new_pid = compute_patch_id(NEW_BASE, NEW_HEAD)
    print(f"verified patch-id: {verified_pid} (expected {VERIFIED_PATCH_ID})")
    print(f"new patch-id:      {new_pid} (expected {EXPECTED_NEW_PATCH_ID})")

    item2_ok = names_match and raw_match and no_new_deleted and added_sorted_equal
    report["items"]["2"] = {
        "pass": item2_ok,
        "names_match": names_match,
        "raw_excl_ledger_match": raw_match,
        "new_ledger_deleted_count": len(new_deleted),
        "new_ledger_added_count": len(new_added),
        "old_ledger_added_count": len(old_added),
        "sorted_added_equal": added_sorted_equal,
        "verified_patch_id": verified_pid,
        "new_patch_id": new_pid,
    }

    # --- Item 3: Formal changes in catchup ---
    print("\n=== ITEM 3: FORMAL CHANGES IN CATCHUP ===")
    guard_res = run_git(
        [
            "diff",
            "--name-only",
            VERIFIED_BASE,
            NEW_BASE,
            "--",
            "scripts",
            ".github/workflows/formal-lab.yml",
            ".github/workflows/formal-math.yml",
        ]
    )
    guard_files = [x for x in guard_res.stdout.splitlines() if x.strip()]
    print(f"scripts/workflows changed: rc={guard_res.returncode}, count={len(guard_files)}, files={guard_files}")

    fm_mdrt_res = run_git(
        ["diff", "--name-only", "--diff-filter=MDRT", VERIFIED_BASE, NEW_BASE, "--", "formal_math"]
    )
    fm_mdrt_files = [x for x in fm_mdrt_res.stdout.splitlines() if x.strip()]
    print(f"formal_math MDRT changed: rc={fm_mdrt_res.returncode}, count={len(fm_mdrt_files)}, files={fm_mdrt_files}")

    fm_all_res = run_git(["diff", "--name-status", VERIFIED_BASE, NEW_BASE, "--", "formal_math"])
    print("formal_math all changes:\n" + fm_all_res.stdout.strip())

    fl_log_res = run_git(["log", "--format=%H", f"{VERIFIED_BASE}..{NEW_BASE}", "--", "formal_lab"])
    fl_commits = [x.strip() for x in fl_log_res.stdout.splitlines() if x.strip()]
    fl_commits_set = set(fl_commits)
    fl_commits_match = (fl_log_res.returncode == 0 and fl_commits_set == EXPECTED_FORMAL_LAB_COMMITS and len(fl_commits) == len(EXPECTED_FORMAL_LAB_COMMITS))
    print(f"formal_lab commits: rc={fl_log_res.returncode}, commits={fl_commits}, exact_match={fl_commits_match}")

    item3_ok = (
        guard_res.returncode == 0
        and len(guard_files) == 0
        and fm_mdrt_res.returncode == 0
        and len(fm_mdrt_files) == 0
        and fl_commits_match
    )
    report["items"]["3"] = {
        "pass": item3_ok,
        "guard_files": guard_files,
        "fm_mdrt_files": fm_mdrt_files,
        "fm_all_changes": fm_all_res.stdout.splitlines(),
        "fl_commits": fl_commits,
        "fl_commits_match": fl_commits_match,
    }

    # --- Item 4: Ledger merge correctness ---
    print("\n=== ITEM 4: LEDGER MERGE CORRECTNESS ===")
    base_ledger_res = run_git(["show", f"{NEW_BASE}:formal_lab/ledger.jsonl"])
    head_ledger_res = run_git(["show", f"{NEW_HEAD}:formal_lab/ledger.jsonl"])
    base_lines = base_ledger_res.stdout.splitlines()
    head_lines = head_ledger_res.stdout.splitlines()
    print(f"new_base ledger lines: {len(base_lines)}")
    print(f"new_head ledger lines: {len(head_lines)} (expected {len(base_lines) + 60}, and 691)")

    count_ok = (len(head_lines) == len(base_lines) + 60) and (len(head_lines) == 691)

    json_ok = True
    names = []
    for idx, line in enumerate(head_lines, 1):
        try:
            obj = json.loads(line)
        except Exception as e:
            print(f"invalid JSON at line {idx}: {e}")
            json_ok = False
            break
        if not isinstance(obj, dict) or not isinstance(obj.get("name"), str):
            print(f"missing or non-str name at line {idx}")
            json_ok = False
            break
        names.append(obj["name"])

    strictly_sorted = json_ok and all(names[i] < names[i + 1] for i in range(len(names) - 1))
    no_dups = json_ok and (len(names) == len(set(names)))
    print(f"valid JSON: {json_ok}, strictly ascending by name: {strictly_sorted}, no duplicate names: {no_dups}")

    # Check base_lines appear verbatim and in same relative order in head_lines
    base_idx = 0
    remaining_lines = []
    for line in head_lines:
        if base_idx < len(base_lines) and line == base_lines[base_idx]:
            base_idx += 1
        else:
            remaining_lines.append(line)
    base_subseq_ok = (base_idx == len(base_lines))
    remaining_matches_verified = (sorted(remaining_lines) == sorted(old_added)) and (len(remaining_lines) == 60)
    print(f"new_base lines preserved verbatim in relative order: {base_subseq_ok} ({base_idx}/{len(base_lines)})")
    print(f"remaining lines ({len(remaining_lines)}) exactly equal verified added lines ({len(old_added)}): {remaining_matches_verified}")

    item4_ok = count_ok and json_ok and strictly_sorted and no_dups and base_subseq_ok and remaining_matches_verified
    report["items"]["4"] = {
        "pass": item4_ok,
        "base_line_count": len(base_lines),
        "head_line_count": len(head_lines),
        "count_ok": count_ok,
        "json_ok": json_ok,
        "strictly_sorted": strictly_sorted,
        "no_dups": no_dups,
        "base_subseq_ok": base_subseq_ok,
        "remaining_matches_verified": remaining_matches_verified,
    }

    # --- Item 6: High-risk paths ---
    print("\n=== ITEM 6: HIGH-RISK PATHS ===")
    catchup_raw = run_git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", VERIFIED_BASE, NEW_BASE], text=False)
    pr_raw = run_git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD], text=False)
    catchup_paths = parse_raw_z_paths(catchup_raw.stdout)
    pr_paths = parse_raw_z_paths(pr_raw.stdout)
    print(f"catchup path count: {len(catchup_paths)}, pr path count: {len(pr_paths)}")

    hits = []
    for scope, paths in [("verified_base..new_base", catchup_paths), ("new_base..new_head", pr_paths)]:
        for p in paths:
            for pat in LIVE_TRADING_PATTERNS:
                if pat.search(p):
                    hits.append({"scope": scope, "category": "实盘下单与资金", "path": p, "pattern": pat.pattern})
            for pat in SECRET_PATTERNS:
                if pat.search(p):
                    hits.append({"scope": scope, "category": "密钥与凭证", "path": p, "pattern": pat.pattern})

    print(f"high-risk hits: {len(hits)}")
    for h in hits:
        print("  HIT:", h)

    item6_ok = (catchup_raw.returncode == 0 and pr_raw.returncode == 0 and len(hits) == 0)
    report["items"]["6"] = {
        "pass": item6_ok,
        "catchup_path_count": len(catchup_paths),
        "pr_path_count": len(pr_paths),
        "hits": hits,
    }

    print("\n=== SUMMARY JSON ===")
    print(json.dumps(report, ensure_ascii=False, indent=2))
    all_ok = all(report["items"][k]["pass"] for k in ["1", "2", "3", "4", "6"])
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
