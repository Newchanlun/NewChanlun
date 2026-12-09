#!/usr/bin/env python3
import json
import re
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-rebind-2710/repo"
VERIFIED_BASE = "481c72f77b2b3087662ddcb14560c54b0ef64092"
VERIFIED_HEAD = "3aff91fe090c5401d3648fba35c1a6c25fa21add"
NEW_BASE = "b32c089cc3566ec211e2c2eed4fa625200be49d8"
NEW_HEAD = "2f26b0333e8958c4fa58cc3c9dbef7b29fb75d98"

EXPECTED_PATHS = sorted([
    "formal_lab/ChanLab/Proved/Tower/WiderInvariance.lean",
    "formal_lab/tools/smallmodel/tower_wider.json",
    "formal_lab/tools/sm.py",
    "formal_lab/tools/sm_mine.py",
    "formal_lab/README.md",
    "formal_lab/ledger.jsonl",
])

def run_git(args, text=True):
    return subprocess.run(
        ["git", "-C", REPO] + args,
        capture_output=True,
        text=text,
    )

print("=== ITEM 1: ANCESTRY & REMOTE MAIN ===")
pairs = [
    ("verified_base", VERIFIED_BASE, "verified_head", VERIFIED_HEAD),
    ("verified_head", VERIFIED_HEAD, "new_head", NEW_HEAD),
    ("new_base", NEW_BASE, "new_head", NEW_HEAD),
    ("verified_base", VERIFIED_BASE, "new_base", NEW_BASE),
]
item1_ok = True
for n1, c1, n2, c2 in pairs:
    r = run_git(["merge-base", "--is-ancestor", c1, c2])
    print(f"merge-base --is-ancestor {n1}({c1[:10]}) {n2}({c2[:10]}): rc={r.returncode}")
    if r.returncode != 0:
        item1_ok = False

r_ls = run_git(["ls-remote", "origin", "refs/heads/main"])
remote_main = r_ls.stdout.strip().split()[0] if r_ls.returncode == 0 and r_ls.stdout.strip() else ""
print(f"ls-remote origin refs/heads/main: rc={r_ls.returncode} sha={remote_main} match={remote_main == NEW_BASE}")
if r_ls.returncode != 0 or remote_main != NEW_BASE:
    item1_ok = False
print(f"ITEM 1 RESULT: {'PASS' if item1_ok else 'BLOCK'}")

print("\n=== PATCH ID ===")
p1 = subprocess.Popen(["git", "-C", REPO, "diff", NEW_BASE, NEW_HEAD], stdout=subprocess.PIPE)
p2 = subprocess.Popen(["git", "patch-id", "--stable"], stdin=p1.stdout, stdout=subprocess.PIPE, text=True)
p1.stdout.close()
out_pid, _ = p2.communicate()
p1.wait()
patch_id = out_pid.strip().split()[0] if out_pid.strip() else ""
print(f"git diff {NEW_BASE[:10]} {NEW_HEAD[:10]} | git patch-id --stable: rc={p2.returncode} patch_id={patch_id}")

print("\n=== ITEM 2: DIFF SURFACE & NON-LEDGER BLOBS ===")
r_names = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD])
actual_paths = sorted([line for line in r_names.stdout.splitlines() if line.strip()])
print(f"diff --name-only rc={r_names.returncode} count={len(actual_paths)}")
for p in actual_paths:
    print(f"  - {p}")
item2_ok = (r_names.returncode == 0 and actual_paths == EXPECTED_PATHS)
print(f"paths exact match: {actual_paths == EXPECTED_PATHS}")

for p in EXPECTED_PATHS:
    if p == "formal_lab/ledger.jsonl":
        continue
    r_v = run_git(["rev-parse", f"{VERIFIED_HEAD}:{p}"])
    r_n = run_git(["rev-parse", f"{NEW_HEAD}:{p}"])
    same = (r_v.returncode == 0 and r_n.returncode == 0 and r_v.stdout.strip() == r_n.stdout.strip())
    print(f"blob {p}: verified_head={r_v.stdout.strip()} new_head={r_n.stdout.strip()} same={same}")
    if not same:
        if p == "formal_lab/README.md":
            d_new = run_git(["diff", NEW_BASE, NEW_HEAD, "--", p]).stdout
            d_ver = run_git(["diff", VERIFIED_BASE, VERIFIED_HEAD, "--", p]).stdout
            print("README.md differs, comparing diff hunks...")
            lines_new = [l for l in d_new.splitlines() if (l.startswith("+") or l.startswith("-")) and not l.startswith("+++") and not l.startswith("---")]
            lines_ver = [l for l in d_ver.splitlines() if (l.startswith("+") or l.startswith("-")) and not l.startswith("+++") and not l.startswith("---")]
            print(f"README.md +/- lines identical: {lines_new == lines_ver}")
            if lines_new != lines_ver:
                item2_ok = False
        else:
            item2_ok = False
print(f"ITEM 2 RESULT: {'PASS' if item2_ok else 'BLOCK'}")

print("\n=== ITEM 3: LEDGER MERGE VERIFICATION ===")
def get_blob_bytes(rev, path):
    r = run_git(["show", f"{rev}:{path}"], text=False)
    assert r.returncode == 0, f"failed git show {rev}:{path}"
    return r.stdout

b_vbase = get_blob_bytes(VERIFIED_BASE, "formal_lab/ledger.jsonl")
b_vhead = get_blob_bytes(VERIFIED_HEAD, "formal_lab/ledger.jsonl")
b_nbase = get_blob_bytes(NEW_BASE, "formal_lab/ledger.jsonl")
b_nhead = get_blob_bytes(NEW_HEAD, "formal_lab/ledger.jsonl")

def split_lines_strict(raw: bytes):
    ends_single_nl = raw.endswith(b"\n") and not raw.endswith(b"\n\n")
    lines = raw.splitlines(keepends=False)
    return lines, ends_single_nl

l_vbase, _ = split_lines_strict(b_vbase)
l_vhead, _ = split_lines_strict(b_vhead)
l_nbase, _ = split_lines_strict(b_nbase)
l_nhead, nhead_single_nl = split_lines_strict(b_nhead)

s_vbase = set(l_vbase)
s_vhead = set(l_vhead)
s_nbase = set(l_nbase)
s_nhead = set(l_nhead)

added_in_pr = [line for line in l_vhead if line not in s_vbase]
removed_in_pr = [line for line in l_vbase if line not in s_vhead]

print(f"verified_base lines: {len(l_vbase)} (unique {len(s_vbase)})")
print(f"verified_head lines: {len(l_vhead)} (unique {len(s_vhead)})")
print(f"PR added lines: {len(added_in_pr)}, PR removed lines: {len(removed_in_pr)}")
for line in added_in_pr:
    obj = json.loads(line.decode("utf-8"))
    print(f"  + {obj['name']}")

print(f"new_base lines: {len(l_nbase)} (unique {len(s_nbase)})")
print(f"new_head lines: {len(l_nhead)} (unique {len(s_nhead)})")
print(f"new_head ends with single newline: {nhead_single_nl}")

expected_set = s_nbase | set(added_in_pr)
names_nhead = [json.loads(line.decode("utf-8"))["name"] for line in l_nhead]
no_dup_names = (len(names_nhead) == len(set(names_nhead)))
is_sorted_by_name = (names_nhead == sorted(names_nhead))

item3_ok = (
    len(l_nbase) == 363
    and len(added_in_pr) == 5
    and len(removed_in_pr) == 0
    and len(l_nhead) == 368
    and s_nhead == expected_set
    and no_dup_names
    and is_sorted_by_name
    and nhead_single_nl
)
print(f"set exact match (new_base U pr_added): {s_nhead == expected_set}")
print(f"no duplicate names: {no_dup_names}")
print(f"sorted by name: {is_sorted_by_name}")
print(f"ITEM 3 RESULT: {'PASS' if item3_ok else 'BLOCK'}")

print("\n=== ITEM 6: HUMAN CONFIRMATION PATHS ===")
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

def check_range_paths(label, a, b):
    r = run_git(["diff", "--name-only", "--no-renames", a, b])
    paths = [l for l in r.stdout.splitlines() if l.strip()]
    hits = []
    for p in paths:
        for pat in LIVE_TRADING_PATTERNS:
            if pat.search(p):
                hits.append(("live_trading", p, pat.pattern))
        for pat in SECRET_PATTERNS:
            if pat.search(p):
                hits.append(("secrets", p, pat.pattern))
    print(f"range {label} ({a[:10]}..{b[:10]}): rc={r.returncode} files={len(paths)} hits={len(hits)}")
    for p in paths:
        print(f"  path: {p}")
    for h in hits:
        print(f"  HIT: {h}")
    return r.returncode == 0 and len(hits) == 0

ok_6a = check_range_paths("verified_base..new_base", VERIFIED_BASE, NEW_BASE)
ok_6b = check_range_paths("new_base..new_head", NEW_BASE, NEW_HEAD)
item6_ok = ok_6a and ok_6b
print(f"ITEM 6 RESULT: {'PASS' if item6_ok else 'BLOCK'}")
