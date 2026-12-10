#!/usr/bin/env python3
import json
import os
import re
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-rebind-2728/repo"
VERIFIED_BASE = "6fd8e944a2048893c5fcc6058b3117702352b7b1"
VERIFIED_HEAD = "837fdc93731e5753fdb35ba05a2faac7aebd3a1c"
NEW_BASE = "be33c71054fd4473c18ef4f9968ebc760bcebbd5"
NEW_HEAD = "0877a9f7b8965d6713f05a45a3d7eea3372c821f"

EXPECTED_FORMAL_LAB_COMMITS = {
    "091ae68fa907c77d3bdc802e00765bd58bfc0bfb",  # #2720
    "a39ce54c533a148bcb4d9bf4053afd927cc5fbc3",  # #2723
    "332aad854eddfc4e79bf2f9fc4427e20de81840d",  # #2724
    "71b85f9ff3cfeaf26ff053a489f1ba4845c034c3",  # #2727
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


def run_git(args, check=False):
    env = os.environ.copy()
    env["GIT_PAGER"] = "cat"
    res = subprocess.run(
        ["git", "--no-pager"] + args,
        cwd=REPO,
        env=env,
        capture_output=True,
    )
    if check and res.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed ({res.returncode}): {res.stderr.decode('utf-8', 'replace')}")
    return res


def compute_patch_id(base, head):
    diff_res = run_git(["diff", base, head], check=True)
    env = os.environ.copy()
    env["GIT_PAGER"] = "cat"
    pid_res = subprocess.run(
        ["git", "--no-pager", "patch-id", "--stable"],
        cwd=REPO,
        env=env,
        input=diff_res.stdout,
        capture_output=True,
        check=True,
    )
    return pid_res.stdout.decode("utf-8").strip().split()[0]


def parse_diff_added_removed(diff_bytes):
    lines = diff_bytes.decode("utf-8").splitlines()
    added = []
    removed = []
    for line in lines:
        if line.startswith("+++ ") or line.startswith("--- ") or line.startswith("@@ ") or line.startswith("diff --git") or line.startswith("index "):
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
        entry = parts[i]
        if not entry:
            i += 1
            continue
        if entry.startswith(b":"):
            if i + 1 < len(parts):
                paths.append(parts[i + 1].decode("utf-8", "replace"))
            i += 2
        else:
            i += 1
    return paths


def main():
    results = {}

    print("=== CHECK 1: LINEAGE ===")
    pairs = [
        ("verified_base_anc_verified_head", VERIFIED_BASE, VERIFIED_HEAD),
        ("verified_head_anc_new_head", VERIFIED_HEAD, NEW_HEAD),
        ("new_base_anc_new_head", NEW_BASE, NEW_HEAD),
        ("verified_base_anc_new_base", VERIFIED_BASE, NEW_BASE),
    ]
    c1_ok = True
    c1_details = {}
    for label, a, b in pairs:
        r = run_git(["merge-base", "--is-ancestor", a, b])
        print(f"merge-base --is-ancestor {a} {b} => exit {r.returncode}")
        c1_details[label] = r.returncode
        if r.returncode != 0:
            c1_ok = False

    ls_r = run_git(["ls-remote", "origin", "refs/heads/main"], check=True)
    remote_main = ls_r.stdout.decode("utf-8").strip().split()[0]
    print(f"ls-remote origin refs/heads/main => {remote_main}")
    c1_details["remote_main"] = remote_main
    # Ensure remote_main is fetched locally
    run_git(["fetch", "origin", "main"], check=True)
    r_rm = run_git(["merge-base", "--is-ancestor", NEW_BASE, remote_main])
    print(f"merge-base --is-ancestor {NEW_BASE} {remote_main} => exit {r_rm.returncode}")
    c1_details["new_base_anc_remote_main"] = r_rm.returncode
    c1_details["main_advanced_after_new_base"] = (remote_main != NEW_BASE)
    if r_rm.returncode != 0:
        c1_ok = False
    results["check1"] = {"pass": c1_ok, "details": c1_details}

    print("\n=== CHECK 2: PR BYTES & PATCH-ID ===")
    names_ver = run_git(["diff", "--name-only", VERIFIED_BASE, VERIFIED_HEAD], check=True).stdout
    names_new = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD], check=True).stdout
    names_eq = (names_ver == names_new)
    print(f"diff --name-only equal: {names_eq} (count={len(names_new.decode().splitlines())})")

    raw_ver = run_git(["diff", "--raw", "--no-renames", "--no-abbrev", VERIFIED_BASE, VERIFIED_HEAD, "--", ".", ":!formal_lab/ledger.jsonl"], check=True).stdout
    raw_new = run_git(["diff", "--raw", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD, "--", ".", ":!formal_lab/ledger.jsonl"], check=True).stdout
    raw_eq = (raw_ver == raw_new)
    print(f"diff --raw (excluding ledger) equal: {raw_eq}")

    ledger_diff_ver = run_git(["diff", "-U0", VERIFIED_BASE, VERIFIED_HEAD, "--", "formal_lab/ledger.jsonl"], check=True).stdout
    ledger_diff_new = run_git(["diff", "-U0", NEW_BASE, NEW_HEAD, "--", "formal_lab/ledger.jsonl"], check=True).stdout
    ver_added, ver_removed = parse_diff_added_removed(ledger_diff_ver)
    new_added, new_removed = parse_diff_added_removed(ledger_diff_new)
    no_removed = (len(new_removed) == 0)
    added_sorted_eq = (sorted(ver_added) == sorted(new_added))
    print(f"verified ledger diff: +{len(ver_added)} -{len(ver_removed)}")
    print(f"new ledger diff: +{len(new_added)} -{len(new_removed)}")
    print(f"new ledger diff no removed: {no_removed}, sorted added equal: {added_sorted_eq}")

    pid_ver = compute_patch_id(VERIFIED_BASE, VERIFIED_HEAD)
    pid_new = compute_patch_id(NEW_BASE, NEW_HEAD)
    print(f"patch_id verified_base..verified_head: {pid_ver}")
    print(f"patch_id new_base..new_head:           {pid_new}")

    c2_ok = names_eq and raw_eq and no_removed and added_sorted_eq
    results["check2"] = {
        "pass": c2_ok,
        "names_eq": names_eq,
        "file_count": len(names_new.decode().splitlines()),
        "raw_eq": raw_eq,
        "ver_added": len(ver_added),
        "ver_removed": len(ver_removed),
        "new_added": len(new_added),
        "new_removed": len(new_removed),
        "added_sorted_eq": added_sorted_eq,
        "patch_id_verified": pid_ver,
        "patch_id_new": pid_new,
    }

    print("\n=== CHECK 3: MAINLINE FORMAL CHANGES ===")
    r_wf = run_git(["diff", "--name-only", VERIFIED_BASE, NEW_BASE, "--", "scripts", ".github/workflows/formal-lab.yml", ".github/workflows/formal-math.yml"], check=True)
    wf_files = [x for x in r_wf.stdout.decode().splitlines() if x.strip()]
    print(f"scripts / formal workflows changed: {wf_files}")

    r_fm_mdrt = run_git(["diff", "--name-only", "--diff-filter=MDRT", VERIFIED_BASE, NEW_BASE, "--", "formal_math"], check=True)
    fm_mdrt_files = [x for x in r_fm_mdrt.stdout.decode().splitlines() if x.strip()]
    print(f"formal_math MDRT files: {fm_mdrt_files}")

    r_fm_add = run_git(["diff", "--name-only", "--diff-filter=A", VERIFIED_BASE, NEW_BASE, "--", "formal_math"], check=True)
    fm_add_files = [x for x in r_fm_add.stdout.decode().splitlines() if x.strip()]
    print(f"formal_math Added files ({len(fm_add_files)}): {fm_add_files}")

    r_fl_log = run_git(["log", "--format=%H", f"{VERIFIED_BASE}..{NEW_BASE}", "--", "formal_lab"], check=True)
    fl_commits = [x.strip() for x in r_fl_log.stdout.decode().splitlines() if x.strip()]
    r_fl_oneline = run_git(["log", "--oneline", f"{VERIFIED_BASE}..{NEW_BASE}", "--", "formal_lab"], check=True)
    print(f"formal_lab commits ({len(fl_commits)}):")
    print(r_fl_oneline.stdout.decode().strip())
    fl_exact = (set(fl_commits) == EXPECTED_FORMAL_LAB_COMMITS and len(fl_commits) == len(EXPECTED_FORMAL_LAB_COMMITS))
    print(f"formal_lab commits exact match: {fl_exact}")

    c3_ok = (len(wf_files) == 0) and (len(fm_mdrt_files) == 0) and fl_exact
    results["check3"] = {
        "pass": c3_ok,
        "wf_files": wf_files,
        "fm_mdrt_files": fm_mdrt_files,
        "fm_add_count": len(fm_add_files),
        "fl_commits": fl_commits,
        "fl_exact": fl_exact,
    }

    print("\n=== CHECK 4: LEDGER MERGE ===")
    nb_ledger = run_git(["show", f"{NEW_BASE}:formal_lab/ledger.jsonl"], check=True).stdout.decode("utf-8").splitlines()
    nh_ledger = run_git(["show", f"{NEW_HEAD}:formal_lab/ledger.jsonl"], check=True).stdout.decode("utf-8").splitlines()
    print(f"new_base ledger lines: {len(nb_ledger)}, new_head ledger lines: {len(nh_ledger)}")

    line_count_ok = (len(nh_ledger) == len(nb_ledger) + 150) and (len(nh_ledger) == 841)
    json_ok = True
    names = []
    for idx, line in enumerate(nh_ledger, 1):
        try:
            obj = json.loads(line)
            if not isinstance(obj, dict) or "name" not in obj or not isinstance(obj["name"], str):
                print(f"Line {idx} missing string 'name'")
                json_ok = False
                break
            names.append(obj["name"])
        except Exception as e:
            print(f"Line {idx} invalid JSON: {e}")
            json_ok = False
            break

    strict_asc = all(names[i] < names[i + 1] for i in range(len(names) - 1)) if json_ok else False
    no_dups = (len(names) == len(set(names))) if json_ok else False

    # Subsequence check for new_base lines in new_head
    it = iter(enumerate(nh_ledger))
    matched_indices = set()
    subseq_ok = True
    for nb_line in nb_ledger:
        found = False
        for idx, nh_line in it:
            if nh_line == nb_line:
                matched_indices.add(idx)
                found = True
                break
        if not found:
            subseq_ok = False
            break

    extra_lines = [nh_ledger[i] for i in range(len(nh_ledger)) if i not in matched_indices]
    extra_exact = (sorted(extra_lines) == sorted(ver_added)) and (len(extra_lines) == 150)

    print(f"line_count_ok (841 = {len(nb_ledger)}+150): {line_count_ok}")
    print(f"json_ok: {json_ok}, strict_asc: {strict_asc}, no_dups: {no_dups}")
    print(f"new_base subsequence preserved: {subseq_ok}")
    print(f"remaining lines ({len(extra_lines)}) exact match verified added: {extra_exact}")

    c4_ok = line_count_ok and json_ok and strict_asc and no_dups and subseq_ok and extra_exact
    results["check4"] = {
        "pass": c4_ok,
        "nb_lines": len(nb_ledger),
        "nh_lines": len(nh_ledger),
        "line_count_ok": line_count_ok,
        "json_ok": json_ok,
        "strict_asc": strict_asc,
        "no_dups": no_dups,
        "subseq_ok": subseq_ok,
        "extra_exact": extra_exact,
    }

    print("\n=== CHECK 6: HUMAN CONFIRMATION PATHS ===")
    raw_mainline = run_git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", VERIFIED_BASE, NEW_BASE], check=True).stdout
    raw_pr = run_git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD], check=True).stdout
    paths_mainline = parse_raw_z_paths(raw_mainline)
    paths_pr = parse_raw_z_paths(raw_pr)
    all_paths = sorted(set(paths_mainline + paths_pr))
    print(f"Total paths scanned: mainline={len(paths_mainline)}, pr={len(paths_pr)}, union={len(all_paths)}")

    hits_live = []
    hits_secret = []
    for p in all_paths:
        for pat in LIVE_TRADING_PATTERNS:
            if pat.search(p):
                hits_live.append((p, pat.pattern))
        for pat in SECRET_PATTERNS:
            if pat.search(p):
                hits_secret.append((p, pat.pattern))

    print(f"Live trading hits: {hits_live}")
    print(f"Secret hits: {hits_secret}")
    c6_ok = (len(hits_live) == 0) and (len(hits_secret) == 0)
    results["check6"] = {
        "pass": c6_ok,
        "mainline_path_count": len(paths_mainline),
        "pr_path_count": len(paths_pr),
        "hits_live": hits_live,
        "hits_secret": hits_secret,
    }

    print("\n=== SUMMARY JSON ===")
    print(json.dumps(results, indent=2, ensure_ascii=False))
    with open("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2728/verify_git_results.json", "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, ensure_ascii=False)

    all_ok = all(v["pass"] for v in results.values())
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
