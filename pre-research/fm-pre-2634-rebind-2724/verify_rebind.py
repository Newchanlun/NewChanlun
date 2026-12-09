#!/usr/bin/env python3
import json
import re
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-rebind-2724/repo"
VERIFIED_BASE = "6fd8e944a2048893c5fcc6058b3117702352b7b1"
VERIFIED_HEAD = "ccc438ab1155907abacfb4180b8feb335d0d4c40"
NEW_BASE = "2663371682bef0190d9b2f47372d38bd724701f3"
NEW_HEAD = "bdd15c5a09e6917caeb240ff3057c1429e353285"

EXPECTED_FORMAL_LAB_COMMITS = [
    "a39ce54c533a148bcb4d9bf4053afd927cc5fbc3",
    "091ae68fa907c77d3bdc802e00765bd58bfc0bfb",
]

LIVE_PATTERNS = [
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
    cmd = ["git", "--no-pager", "-C", REPO] + args
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out = res.stdout.decode("utf-8", errors="replace") if text else res.stdout
    err = res.stderr.decode("utf-8", errors="replace") if text else res.stderr
    return res.returncode, out, err


def run_patch_id(a, b):
    p1 = subprocess.Popen(
        ["git", "--no-pager", "-C", REPO, "diff", a, b],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    p2 = subprocess.Popen(
        ["git", "patch-id", "--stable"],
        stdin=p1.stdout,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    p1.stdout.close()
    out, err = p2.communicate()
    p1.wait()
    return p1.returncode, p2.returncode, out.decode("utf-8").strip(), err.decode("utf-8").strip()


def extract_diff_lines(diff_text):
    added = []
    deleted = []
    for line in diff_text.splitlines():
        if line.startswith("+++") or line.startswith("---"):
            continue
        if line.startswith("+"):
            added.append(line[1:])
        elif line.startswith("-"):
            deleted.append(line[1:])
    return added, deleted


def parse_raw_z_paths(raw_bytes):
    parts = raw_bytes.split(b"\x00")
    paths = []
    i = 0
    while i < len(parts):
        if not parts[i]:
            i += 1
            continue
        # format: :<oldmode> <newmode> <oldsha> <newsha> <status>\0<path>\0
        if i + 1 < len(parts):
            paths.append(parts[i + 1].decode("utf-8", errors="replace"))
        i += 2
    return paths


def main():
    results = {"items": {}, "observations": []}

    # --- Item 1: Lineage ---
    pairs = [
        ("verified_base->verified_head", VERIFIED_BASE, VERIFIED_HEAD),
        ("verified_head->new_head", VERIFIED_HEAD, NEW_HEAD),
        ("new_base->new_head", NEW_BASE, NEW_HEAD),
        ("verified_base->new_base", VERIFIED_BASE, NEW_BASE),
    ]
    item1_checks = {}
    item1_ok = True
    for label, a, b in pairs:
        rc, _, err = run_git(["merge-base", "--is-ancestor", a, b])
        item1_checks[label] = {"rc": rc, "err": err.strip()}
        if rc != 0:
            item1_ok = False

    rc_ls, out_ls, err_ls = run_git(["ls-remote", "origin", "refs/heads/main"])
    remote_main = out_ls.strip().split()[0] if rc_ls == 0 and out_ls.strip() else ""
    if remote_main and remote_main != NEW_BASE:
        run_git(["fetch", "origin", "main"])
        results["observations"].append(f"origin/main moved ahead of new_base: {remote_main}")
    rc_rm, _, err_rm = run_git(["merge-base", "--is-ancestor", NEW_BASE, remote_main]) if remote_main else (1, "", "no remote_main")
    item1_checks["ls_remote_main"] = {"rc": rc_ls, "sha": remote_main}
    item1_checks["new_base->remote_main"] = {"rc": rc_rm, "err": err_rm.strip()}
    if rc_ls != 0 or rc_rm != 0:
        item1_ok = False
    results["items"]["1_lineage"] = {"pass": item1_ok, "details": item1_checks}

    # --- Item 2: PR bytes unchanged ---
    rc_n1, n_new, _ = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD])
    rc_n2, n_ver, _ = run_git(["diff", "--name-only", VERIFIED_BASE, VERIFIED_HEAD])
    names_equal = (rc_n1 == 0 and rc_n2 == 0 and n_new == n_ver)

    rc_r1, r_new, _ = run_git(
        ["diff", "--raw", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD, "--", ".", ":!formal_lab/ledger.jsonl"],
        text=False,
    )
    rc_r2, r_ver, _ = run_git(
        ["diff", "--raw", "--no-renames", "--no-abbrev", VERIFIED_BASE, VERIFIED_HEAD, "--", ".", ":!formal_lab/ledger.jsonl"],
        text=False,
    )
    raw_excl_equal = (rc_r1 == 0 and rc_r2 == 0 and r_new == r_ver)

    rc_ld1, ld_new, _ = run_git(["diff", "-U0", NEW_BASE, NEW_HEAD, "--", "formal_lab/ledger.jsonl"])
    rc_ld2, ld_ver, _ = run_git(["diff", "-U0", VERIFIED_BASE, VERIFIED_HEAD, "--", "formal_lab/ledger.jsonl"])
    added_new, deleted_new = extract_diff_lines(ld_new)
    added_ver, deleted_ver = extract_diff_lines(ld_ver)
    ledger_no_del = (len(deleted_new) == 0)
    ledger_added_equal = (sorted(added_new) == sorted(added_ver))

    p_rc1, p_rc2, ver_pid_line, _ = run_patch_id(VERIFIED_BASE, VERIFIED_HEAD)
    p_rc3, p_rc4, new_pid_line, _ = run_patch_id(NEW_BASE, NEW_HEAD)
    ver_pid = ver_pid_line.split()[0] if ver_pid_line else ""
    new_pid = new_pid_line.split()[0] if new_pid_line else ""

    item2_ok = names_equal and raw_excl_equal and ledger_no_del and ledger_added_equal
    results["items"]["2_pr_bytes"] = {
        "pass": item2_ok,
        "names_equal": names_equal,
        "file_count": len(n_new.splitlines()),
        "files": n_new.splitlines(),
        "raw_excl_ledger_equal": raw_excl_equal,
        "ledger_new_deleted_count": len(deleted_new),
        "ledger_new_added_count": len(added_new),
        "ledger_ver_added_count": len(added_ver),
        "ledger_added_sorted_equal": ledger_added_equal,
        "verified_patch_id": ver_pid,
        "new_patch_id": new_pid,
    }

    # --- Item 3: Unexpected formal changes in rebase/merge ---
    rc_s, out_s, _ = run_git(
        ["diff", "--name-only", VERIFIED_BASE, NEW_BASE, "--", "scripts", ".github/workflows/formal-lab.yml", ".github/workflows/formal-math.yml"]
    )
    scripts_wf_empty = (rc_s == 0 and out_s.strip() == "")

    rc_fm, out_fm, _ = run_git(
        ["diff", "--name-only", "--diff-filter=MDRT", VERIFIED_BASE, NEW_BASE, "--", "formal_math"]
    )
    fm_mdrt_empty = (rc_fm == 0 and out_fm.strip() == "")

    rc_fma, out_fma, _ = run_git(
        ["diff", "--name-status", VERIFIED_BASE, NEW_BASE, "--", "formal_math"]
    )

    rc_fl, out_fl, _ = run_git(
        ["log", "--format=%H", f"{VERIFIED_BASE}..{NEW_BASE}", "--", "formal_lab"]
    )
    fl_commits = [c for c in out_fl.splitlines() if c.strip()]
    fl_commits_exact = (rc_fl == 0 and set(fl_commits) == set(EXPECTED_FORMAL_LAB_COMMITS) and len(fl_commits) == len(EXPECTED_FORMAL_LAB_COMMITS))

    item3_ok = scripts_wf_empty and fm_mdrt_empty and fl_commits_exact
    results["items"]["3_mainline_formal"] = {
        "pass": item3_ok,
        "scripts_wf_empty": scripts_wf_empty,
        "scripts_wf_files": out_s.splitlines(),
        "fm_mdrt_empty": fm_mdrt_empty,
        "fm_mdrt_files": out_fm.splitlines(),
        "fm_all_changes": out_fma.splitlines(),
        "fl_commits": fl_commits,
        "fl_commits_exact": fl_commits_exact,
    }

    # --- Item 4: Ledger merge correctness ---
    rc_l_nb, l_nb_text, _ = run_git(["show", f"{NEW_BASE}:formal_lab/ledger.jsonl"])
    rc_l_nh, l_nh_text, _ = run_git(["show", f"{NEW_HEAD}:formal_lab/ledger.jsonl"])
    nb_lines = l_nb_text.splitlines()
    nh_lines = l_nh_text.splitlines()

    count_ok = (len(nh_lines) == len(nb_lines) + 71) and (len(nh_lines) == 631)

    valid_json = True
    json_errors = []
    names = []
    for idx, line in enumerate(nh_lines, 1):
        try:
            obj = json.loads(line)
            if not isinstance(obj, dict) or "name" not in obj or not isinstance(obj["name"], str):
                valid_json = False
                json_errors.append(f"line {idx}: missing/non-str name")
            else:
                names.append(obj["name"])
        except Exception as e:
            valid_json = False
            json_errors.append(f"line {idx}: {e}")

    strictly_ascending = all(names[i] < names[i + 1] for i in range(len(names) - 1)) if len(names) == len(nh_lines) else False
    no_dups = (len(set(names)) == len(names))

    # Check every line of new_base appears verbatim in new_head in same relative order
    nb_idx = 0
    remaining = []
    for line in nh_lines:
        if nb_idx < len(nb_lines) and line == nb_lines[nb_idx]:
            nb_idx += 1
        else:
            remaining.append(line)
    nb_subsequence_ok = (nb_idx == len(nb_lines))
    remaining_exact = (sorted(remaining) == sorted(added_ver) and len(remaining) == len(added_ver))

    item4_ok = count_ok and valid_json and strictly_ascending and no_dups and nb_subsequence_ok and remaining_exact
    results["items"]["4_ledger_merge"] = {
        "pass": item4_ok,
        "new_base_lines": len(nb_lines),
        "new_head_lines": len(nh_lines),
        "count_ok": count_ok,
        "valid_json": valid_json,
        "json_errors": json_errors[:5],
        "strictly_ascending": strictly_ascending,
        "no_dups": no_dups,
        "nb_subsequence_ok": nb_subsequence_ok,
        "remaining_count": len(remaining),
        "remaining_exact_match_verified_added": remaining_exact,
    }

    # --- Item 6: High-risk paths ---
    rc_p1, raw_p1, _ = run_git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", VERIFIED_BASE, NEW_BASE], text=False)
    rc_p2, raw_p2, _ = run_git(["diff", "--raw", "-z", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD], text=False)
    paths_base = parse_raw_z_paths(raw_p1)
    paths_pr = parse_raw_z_paths(raw_p2)
    all_paths = sorted(set(paths_base + paths_pr))

    hits_live = []
    hits_secret = []
    for p in all_paths:
        if any(rx.search(p) for rx in LIVE_PATTERNS):
            hits_live.append(p)
        if any(rx.search(p) for rx in SECRET_PATTERNS):
            hits_secret.append(p)

    item6_ok = (rc_p1 == 0 and rc_p2 == 0 and len(hits_live) == 0 and len(hits_secret) == 0)
    results["items"]["6_high_risk_paths"] = {
        "pass": item6_ok,
        "base_path_count": len(paths_base),
        "pr_path_count": len(paths_pr),
        "hits_live": hits_live,
        "hits_secret": hits_secret,
    }

    print(json.dumps(results, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
