#!/usr/bin/env python3
import hashlib
import re
import subprocess
import sys
import yaml

REPO = "/var/tmp/fm-pre-verify-2682-rebind/repo"
OLD_BASE = "85116cdac6f24c2e9e1516e1834097f9758e5dbf"
OLD_HEAD = "ca93083bff4c2db9a551d4f55cb2f7623787e69c"
NEW_BASE = "4feb7777268e30022817a5d7d4ed25eb58a380d8"
NEW_HEAD = "5f8e1891da18d3527b65c6fac240eb00c74a39dd"
EXPECTED_PATCH_ID = "a1bf3d8fc27e467b917dff6ce1281643e0c4a753"
EXPECTED_RUNNER_BLOB = "ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0"


def git(*args, text=True):
    res = subprocess.run(
        ["git", "--no-pager", "-C", REPO, *args],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if text:
        return res.returncode, res.stdout.decode("utf-8"), res.stderr.decode("utf-8")
    return res.returncode, res.stdout, res.stderr


def parse_raw_z(raw_bytes):
    parts = raw_bytes.split(b"\x00")
    entries = []
    i = 0
    while i < len(parts):
        if not parts[i]:
            i += 1
            continue
        meta = parts[i].decode("utf-8")
        path = parts[i + 1].decode("utf-8")
        i += 2
        # meta looks like ":100644 100644 <oid1> <oid2> M"
        fields = meta.lstrip(":").split()
        old_mode, new_mode, old_oid, new_oid, status = fields
        entries.append(
            {
                "old_mode": old_mode,
                "new_mode": new_mode,
                "old_oid": old_oid,
                "new_oid": new_oid,
                "status": status,
                "path": path,
            }
        )
    return entries


def main():
    print("=== 1. RUNNER BLOB ===")
    rc, runner_blob, _ = git("rev-parse", f"{NEW_BASE}:formal_math/verification/runner/run.py")
    runner_blob = runner_blob.strip()
    print(f"rc={rc} runner_blob={runner_blob} match={runner_blob == EXPECTED_RUNNER_BLOB}")

    print("\n=== 2. PARENTS & ANCESTRY ===")
    rc, parents_out, _ = git("show", "-s", "--format=%P", NEW_HEAD)
    parents = parents_out.strip().split()
    print(f"parents={parents} expected=[{OLD_HEAD}, {NEW_BASE}] match={parents == [OLD_HEAD, NEW_BASE]}")
    for label, a, b in [
        ("old_base -> old_head", OLD_BASE, OLD_HEAD),
        ("old_base -> new_base", OLD_BASE, NEW_BASE),
        ("new_base -> new_head", NEW_BASE, NEW_HEAD),
        ("old_head -> new_head", OLD_HEAD, NEW_HEAD),
    ]:
        rc, _, _ = git("merge-base", "--is-ancestor", a, b)
        print(f"is-ancestor {label}: rc={rc}")

    print("\n=== 3. RAW DIFF BYTE IDENTITY & PATCH-ID & FORMAL_MATH TREE ===")
    rc1, raw_old, _ = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", OLD_BASE, OLD_HEAD, text=False)
    rc2, raw_new, _ = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", NEW_BASE, NEW_HEAD, text=False)
    print(
        f"raw_old rc={rc1} len={len(raw_old)} sha256={hashlib.sha256(raw_old).hexdigest()}\n"
        f"raw_new rc={rc2} len={len(raw_new)} sha256={hashlib.sha256(raw_new).hexdigest()}\n"
        f"byte_identical={raw_old == raw_new}"
    )

    rc_d, diff_bytes, _ = git("diff", NEW_BASE, NEW_HEAD, text=False)
    p = subprocess.run(["git", "patch-id", "--stable"], input=diff_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    patch_id_new = p.stdout.decode("utf-8").strip().split()[0]
    rc_d2, diff_bytes_old, _ = git("diff", OLD_BASE, OLD_HEAD, text=False)
    p2 = subprocess.run(["git", "patch-id", "--stable"], input=diff_bytes_old, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    patch_id_old = p2.stdout.decode("utf-8").strip().split()[0]
    print(
        f"patch_id_new={patch_id_new} match_expected={patch_id_new == EXPECTED_PATCH_ID}\n"
        f"patch_id_old={patch_id_old} match_expected={patch_id_old == EXPECTED_PATCH_ID}"
    )

    rc_t1, tree_old, _ = git("rev-parse", "--verify", f"{OLD_HEAD}:formal_math")
    rc_t2, tree_new, _ = git("rev-parse", "--verify", f"{NEW_HEAD}:formal_math")
    tree_old, tree_new = tree_old.strip(), tree_new.strip()
    print(f"tree_old={tree_old} (rc={rc_t1}) tree_new={tree_new} (rc={rc_t2}) equal={tree_old == tree_new}")

    print("\n=== 4. PATH ENUMERATION & INTERSECTION ===")
    pr_entries = parse_raw_z(raw_new)
    rc_m, raw_main, _ = git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", OLD_BASE, NEW_BASE, text=False)
    main_entries = parse_raw_z(raw_main)
    pr_paths = [e["path"] for e in pr_entries]
    main_paths = [e["path"] for e in main_entries]
    print(f"PR path count={len(pr_paths)}")
    for e in pr_entries:
        print(f"  PR: {e['status']} {e['old_mode']}->{e['new_mode']} {e['path']}")
    print(f"Main catch-up path count={len(main_paths)}")
    for e in main_entries:
        print(f"  MAIN: {e['status']} {e['old_mode']}->{e['new_mode']} {e['path']}")

    inter_exact = set(pr_paths) & set(main_paths)
    inter_ci = {p.lower() for p in pr_paths} & {p.lower() for p in main_paths}
    print(f"intersection_exact={sorted(inter_exact)} intersection_ci={sorted(inter_ci)}")

    print("\n=== 5. EXCLUSION & HIGH-RISK CHECKS ON MAIN CATCH-UP ===")
    dir_a_exclusions = [
        ("formal_math", re.compile(r"^formal_math(/|$)", re.I)),
        ("formal-math.yml", re.compile(r"^\.github/workflows/formal-math\.yml$", re.I)),
        ("devskim.yml", re.compile(r"^\.github/workflows/devskim\.yml$", re.I)),
        ("devskim_dir", re.compile(r"^\.github/devskim(/|$)", re.I)),
        ("devskim_json", re.compile(r"^\.github/devskim-.*\.json$", re.I)),
        ("scripts", re.compile(r"^scripts(/|$)", re.I)),
        ("tests", re.compile(r"^tests(/|$)", re.I)),
        ("s_session_tests", re.compile(r"^s_session/tests(/|$)", re.I)),
        ("shipping.md", re.compile(r"^\.agents/playbooks/shipping\.md$", re.I)),
        ("AGENTS.md", re.compile(r"^AGENTS\.md$", re.I)),
        ("root_file", re.compile(r"^[^/]+$")),
    ]
    for path in main_paths:
        if re.match(r"^\.github(/|$)", path, re.I) and not path.startswith(".github/"):
            print(f"  MANAGED_CASE VIOLATION (.github): {path}")
        if re.match(r"^\.github/workflows(/|$)", path, re.I) and not path.startswith(".github/workflows/"):
            print(f"  MANAGED_CASE VIOLATION (.github/workflows): {path}")
        hits = [name for name, pat in dir_a_exclusions if pat.search(path)]
        print(f"  {path}: exclusion_hits={hits}")

    high_risk_live = [
        re.compile(r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$"),
        re.compile(r"^rust/src/(economic_session|trading|funding_record)/"),
        re.compile(r"^rust/src/funding_record\.rs$"),
        re.compile(r"^trading_system/(live|execution)/"),
        re.compile(r"^trading_system/config/broker_config\.py$"),
        re.compile(r"^src/newchan/trading/"),
        re.compile(r"^tws_margin_check\.py$"),
        re.compile(r"^analysis/buy_28316_warrant\.py$"),
    ]
    high_risk_secrets = [
        re.compile(r"\.(pem|key|p12|pfx|p8)$", re.I),
        re.compile(r"(^|/)\.env(\.[^/]*)?$", re.I),
        re.compile(r"(^|/)\.(envrc|netrc|npmrc|pypirc)$", re.I),
        re.compile(r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$", re.I),
        re.compile(r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$", re.I),
    ]
    hr_hits = []
    for path in pr_paths + main_paths:
        if any(p.search(path) for p in high_risk_live) or any(p.search(path) for p in high_risk_secrets):
            hr_hits.append(path)
    print(f"high_risk_hits={hr_hits}")

    print("\n=== 6. CI.YML CONTRACT COMPARISON ===")
    ci_entry = [e for e in main_entries if e["path"] == ".github/workflows/ci.yml"][0]
    print(f"ci.yml modes: old={ci_entry['old_mode']} new={ci_entry['new_mode']} both_100644={ci_entry['old_mode']=='100644' and ci_entry['new_mode']=='100644'}")
    _, ci_old_txt, _ = git("show", f"{OLD_BASE}:.github/workflows/ci.yml")
    _, ci_new_txt, _ = git("show", f"{NEW_BASE}:.github/workflows/ci.yml")
    ci_old = yaml.safe_load(ci_old_txt)
    ci_new = yaml.safe_load(ci_new_txt)

    non_jobs_old = {k: v for k, v in ci_old.items() if k != "jobs"}
    non_jobs_new = {k: v for k, v in ci_new.items() if k != "jobs"}
    print(f"non_jobs_equal={non_jobs_old == non_jobs_new} keys={sorted(str(k) for k in non_jobs_old.keys())}")
    for job_name in ["changes", "test", "ci-ok"]:
        eq = ci_old["jobs"].get(job_name) == ci_new["jobs"].get(job_name)
        print(f"jobs.{job_name} equal={eq}")

    all_job_names = sorted(set(ci_old["jobs"].keys()) | set(ci_new["jobs"].keys()))
    changed_jobs = [j for j in all_job_names if ci_old["jobs"].get(j) != ci_new["jobs"].get(j)]
    print(f"all_changed_jobs_in_ci_yml={changed_jobs}")

    print("\n=== 7. SHIPPING.MD DIRECTION A TEXT CHECK ===")
    _, ship_old, _ = git("show", f"{OLD_BASE}:.agents/playbooks/shipping.md")
    _, ship_new, _ = git("show", f"{NEW_BASE}:.agents/playbooks/shipping.md")
    old_lines = ship_old.splitlines()
    new_lines = ship_new.splitlines()
    dir_a_old = [l for l in old_lines if "方向 A（非受信" in l or "本 PR 改动（`verified_base` 到 `verified_head`）须至少含一条规范小写前缀 `^formal_math/`" in l or "累计追平引入改动（`verified_base` 到 `new_base`）须先拦截受管祖先的大小写变体" in l]
    dir_a_new = [l for l in new_lines if "方向 A（非受信" in l or "本 PR 改动（`verified_base` 到 `verified_head`）须至少含一条规范小写前缀 `^formal_math/`" in l or "累计追平引入改动（`verified_base` 到 `new_base`）须先拦截受管祖先的大小写变体" in l]
    print(f"dir_a_clause_lines_count old={len(dir_a_old)} new={len(dir_a_new)} exact_equal={dir_a_old == dir_a_new}")


if __name__ == "__main__":
    main()
