#!/usr/bin/env python3
import json
import re
import subprocess
import sys
from pathlib import Path

REPO = "/var/tmp/fm-pre-2634-rebind-2716/repo"
VERIFIED_BASE = "e42d1937c0f1e7a69a72f0d7e45bbbb20ff1ae99"
VERIFIED_HEAD = "95bcb39a424c9ef574b3178c9b4e1a4d6610737d"
NEW_BASE = "42ce24275267a4056dff5a648b9cfa6478f0a96e"
NEW_HEAD = "5d057a14428273567a6140b100aaafc9af20f4db"
EXPECTED_PATCH_ID = "631f5814c3ff22b9901bd6dac2fdb6ac8fed5a41"

EXPECTED_LEAN_FILES = [
    "formal_lab/ChanLab/Proved/Tower/BlockLengthBounds.lean",
    "formal_lab/ChanLab/Proved/Tower/DepartureAuto.lean",
    "formal_lab/ChanLab/Proved/Tower/LiveTail.lean",
    "formal_lab/ChanLab/Proved/Tower/SettledParity.lean",
    "formal_lab/ChanLab/Proved/Tower/ShapeCases.lean",
    "formal_lab/ChanLabTools/TowerShape.lean",
]
EXPECTED_ALL_FILES = sorted(EXPECTED_LEAN_FILES + ["formal_lab/ledger.jsonl"])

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


def run_git(args, check=False, text=True):
    return subprocess.run(
        ["git", "-C", REPO] + args,
        capture_output=True,
        text=text,
        check=check,
    )


def main():
    results = {}

    # 1. Ancestry + remote main
    pairs = [
        ("verified_base..verified_head", VERIFIED_BASE, VERIFIED_HEAD),
        ("verified_head..new_head", VERIFIED_HEAD, NEW_HEAD),
        ("new_base..new_head", NEW_BASE, NEW_HEAD),
        ("verified_base..new_base", VERIFIED_BASE, NEW_BASE),
    ]
    ancestry_out = []
    ancestry_ok = True
    for label, anc, desc in pairs:
        r = run_git(["merge-base", "--is-ancestor", anc, desc])
        ancestry_out.append((label, r.returncode))
        if r.returncode != 0:
            ancestry_ok = False
    ls_remote = run_git(["ls-remote", "origin", "refs/heads/main"])
    remote_main = ls_remote.stdout.strip().split()[0] if ls_remote.returncode == 0 and ls_remote.stdout.strip() else ""
    remote_ok = (ls_remote.returncode == 0 and remote_main == NEW_BASE)
    results["item1"] = {
        "ok": ancestry_ok and remote_ok,
        "ancestry": ancestry_out,
        "ls_remote_rc": ls_remote.returncode,
        "remote_main": remote_main,
    }

    # Patch ID check
    p_diff = subprocess.Popen(["git", "-C", REPO, "diff", NEW_BASE, NEW_HEAD], stdout=subprocess.PIPE)
    p_pid = subprocess.Popen(["git", "patch-id", "--stable"], stdin=p_diff.stdout, stdout=subprocess.PIPE, text=True)
    p_diff.stdout.close()
    pid_out, _ = p_pid.communicate()
    p_diff.wait()
    actual_patch_id = pid_out.strip().split()[0] if pid_out.strip() else ""
    results["patch_id"] = {
        "actual": actual_patch_id,
        "expected": EXPECTED_PATCH_ID,
        "match": actual_patch_id == EXPECTED_PATCH_ID,
    }

    # 2. Diff surface & blobs
    diff_names_r = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD])
    actual_files = sorted([x for x in diff_names_r.stdout.splitlines() if x.strip()])
    files_match = (diff_names_r.returncode == 0 and actual_files == EXPECTED_ALL_FILES)
    blob_checks = {}
    blobs_match = True
    for f in EXPECTED_LEAN_FILES:
        b1 = run_git(["rev-parse", f"{VERIFIED_HEAD}:{f}"])
        b2 = run_git(["rev-parse", f"{NEW_HEAD}:{f}"])
        s1 = b1.stdout.strip() if b1.returncode == 0 else f"ERR({b1.returncode})"
        s2 = b2.stdout.strip() if b2.returncode == 0 else f"ERR({b2.returncode})"
        eq = (b1.returncode == 0 and b2.returncode == 0 and s1 == s2)
        blob_checks[f] = {"verified_head": s1, "new_head": s2, "equal": eq}
        if not eq:
            blobs_match = False
    results["item2"] = {
        "ok": files_match and blobs_match,
        "files_rc": diff_names_r.returncode,
        "actual_files": actual_files,
        "blobs": blob_checks,
    }

    # 3. Ledger verification
    def get_blob(rev, path):
        r = run_git(["show", f"{rev}:{path}"], text=False)
        if r.returncode != 0:
            raise RuntimeError(f"git show {rev}:{path} failed: {r.returncode}")
        return r.stdout

    vb_bytes = get_blob(VERIFIED_BASE, "formal_lab/ledger.jsonl")
    vh_bytes = get_blob(VERIFIED_HEAD, "formal_lab/ledger.jsonl")
    nb_bytes = get_blob(NEW_BASE, "formal_lab/ledger.jsonl")
    nh_bytes = get_blob(NEW_HEAD, "formal_lab/ledger.jsonl")

    ends_single_nl = nh_bytes.endswith(b"\n") and not nh_bytes.endswith(b"\n\n")

    vb_lines = vb_bytes.splitlines()
    vh_lines = vh_bytes.splitlines()
    nb_lines = nb_bytes.splitlines()
    nh_lines = nh_bytes.splitlines()

    vb_set = set(vb_lines)
    vh_set = set(vh_lines)
    nb_set = set(nb_lines)
    nh_set = set(nh_lines)

    pr_added_lines = [line for line in vh_lines if line not in vb_set]
    pr_removed_lines = [line for line in vb_lines if line not in vh_set]

    expected_union = nb_set | set(pr_added_lines)
    union_exact = (nh_set == expected_union)
    counts_ok = (
        len(nb_lines) == 404
        and len(nb_set) == 404
        and len(pr_added_lines) == 73
        and len(pr_removed_lines) == 0
        and len(nh_lines) == 477
        and len(nh_set) == 477
        and len(nb_set & set(pr_added_lines)) == 0
    )

    names = [json.loads(line.decode("utf-8"))["name"] for line in nh_lines]
    names_unique = (len(names) == len(set(names)))
    names_sorted = (names == sorted(names))

    results["item3"] = {
        "ok": ends_single_nl and union_exact and counts_ok and names_unique and names_sorted,
        "ends_single_nl": ends_single_nl,
        "nb_count": len(nb_lines),
        "pr_added_count": len(pr_added_lines),
        "pr_removed_count": len(pr_removed_lines),
        "nh_count": len(nh_lines),
        "overlap_nb_pr": len(nb_set & set(pr_added_lines)),
        "union_exact": union_exact,
        "names_unique": names_unique,
        "names_sorted": names_sorted,
    }

    # 6. High-risk paths in verified_base..new_base and new_base..new_head
    def check_range_paths(rev_a, rev_b):
        r = run_git(["diff", "--no-renames", "--name-only", "-z", rev_a, rev_b], text=False)
        if r.returncode != 0:
            raise RuntimeError(f"diff paths failed for {rev_a}..{rev_b}")
        paths = [p.decode("utf-8", errors="replace") for p in r.stdout.split(b"\x00") if p]
        hits = []
        for p in paths:
            for pat in LIVE_TRADING_PATTERNS:
                if pat.search(p):
                    hits.append(("live_trading", p, pat.pattern))
            for pat in SECRET_PATTERNS:
                if pat.search(p):
                    hits.append(("secret", p, pat.pattern))
        return len(paths), paths, hits

    n1, p1, h1 = check_range_paths(VERIFIED_BASE, NEW_BASE)
    n2, p2, h2 = check_range_paths(NEW_BASE, NEW_HEAD)
    results["item6"] = {
        "ok": (len(h1) == 0 and len(h2) == 0),
        "vb_to_nb_count": n1,
        "vb_to_nb_paths": p1,
        "vb_to_nb_hits": h1,
        "nb_to_nh_count": n2,
        "nb_to_nh_paths": p2,
        "nb_to_nh_hits": h2,
    }

    print(json.dumps(results, ensure_ascii=False, indent=2))
    all_ok = results["item1"]["ok"] and results["item2"]["ok"] and results["item3"]["ok"] and results["item6"]["ok"] and results["patch_id"]["match"]
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()
