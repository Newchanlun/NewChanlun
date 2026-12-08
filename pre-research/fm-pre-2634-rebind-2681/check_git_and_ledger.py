#!/usr/bin/env python3
import json
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-rebind-2681/repo"
VERIFIED_HEAD = "da90b7972d1fbc3afe57d3c6d83231a4bf641dc4"
VERIFIED_BASE = "452c9276cf6bd2e8c57f393d39af854d80b6da55"
NEW_HEAD = "fdb3cdfc7a699a10103bf3c71ea8fee320b126ca"
NEW_BASE = "931fe91b72cac43d9a13d4e26d650a731cd3fc2f"

EXPECTED_FILES = [
    "formal_lab/ChanLab/Proved/Tower/Prefix.lean",
    "formal_lab/ChanLab/Proved/Tower/PrefixCases.lean",
    "formal_lab/ChanLabTools/TowerPrefix.lean",
    "formal_lab/ledger.jsonl",
]
LEAN_FILES = EXPECTED_FILES[:3]


def run(cmd, cwd=REPO):
    return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def main():
    failed = False

    print("=== CHECK 1: ANCESTRY & ORIGIN MAIN ===")
    pairs = [
        ("verified_base", VERIFIED_BASE, "verified_head", VERIFIED_HEAD),
        ("verified_head", VERIFIED_HEAD, "new_head", NEW_HEAD),
        ("new_base", NEW_BASE, "new_head", NEW_HEAD),
        ("verified_base", VERIFIED_BASE, "new_base", NEW_BASE),
    ]
    for la, a, lb, b in pairs:
        r = run(["git", "merge-base", "--is-ancestor", a, b])
        print(f"is-ancestor ({la}={a[:10]}, {lb}={b[:10]}): rc={r.returncode}")
        if r.returncode != 0:
            failed = True

    r_ls = run(["git", "ls-remote", "origin", "refs/heads/main"])
    ls_out = r_ls.stdout.decode("utf-8").strip()
    print(f"ls-remote origin refs/heads/main: rc={r_ls.returncode}, out={ls_out!r}")
    remote_main = ls_out.split()[0] if ls_out else ""
    if r_ls.returncode != 0 or remote_main != NEW_BASE:
        print(f"MISMATCH: remote_main={remote_main} != new_base={NEW_BASE}")
        failed = True

    p_diff = run(["git", "diff", NEW_BASE, NEW_HEAD])
    p_pid = subprocess.run(
        ["git", "patch-id", "--stable"],
        input=p_diff.stdout,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    patch_id_out = p_pid.stdout.decode("utf-8").strip()
    print(f"patch-id (new_base..new_head): rc={p_pid.returncode}, out={patch_id_out}")

    print("\n=== CHECK 2: CHANGED FILES & LEAN BLOBS ===")
    r_names = run(["git", "diff", "--name-only", NEW_BASE, NEW_HEAD])
    names = [line for line in r_names.stdout.decode("utf-8").splitlines() if line]
    print(f"diff --name-only rc={r_names.returncode}, files={names}")
    if r_names.returncode != 0 or sorted(names) != sorted(EXPECTED_FILES):
        print(f"MISMATCH: expected {EXPECTED_FILES}, got {names}")
        failed = True

    for path in LEAN_FILES:
        r_v = run(["git", "rev-parse", f"{VERIFIED_HEAD}:{path}"])
        r_n = run(["git", "rev-parse", f"{NEW_HEAD}:{path}"])
        bv = r_v.stdout.decode("utf-8").strip()
        bn = r_n.stdout.decode("utf-8").strip()
        same = (r_v.returncode == 0 and r_n.returncode == 0 and bv == bn)
        print(f"blob {path}: verified={bv}, new={bn}, same={same}")
        if not same:
            failed = True

    print("\n=== CHECK 3: LEDGER MERGE ===")
    def get_lines(commit):
        r = run(["git", "show", f"{commit}:formal_lab/ledger.jsonl"])
        if r.returncode != 0:
            raise RuntimeError(f"git show failed for {commit}: {r.stderr.decode()}")
        raw = r.stdout
        if not raw.endswith(b"\n"):
            print(f"WARN: {commit}:formal_lab/ledger.jsonl does not end with newline")
        return raw.splitlines(keepends=False)

    vb_lines = get_lines(VERIFIED_BASE)
    vh_lines = get_lines(VERIFIED_HEAD)
    nb_lines = get_lines(NEW_BASE)
    nh_lines = get_lines(NEW_HEAD)

    vb_set = set(vb_lines)
    vh_set = set(vh_lines)
    nb_set = set(nb_lines)
    nh_set = set(nh_lines)

    added_in_vh = vh_set - vb_set
    removed_in_vh = vb_set - vh_set

    print(f"counts: verified_base={len(vb_lines)} (uniq {len(vb_set)}), "
          f"verified_head={len(vh_lines)} (uniq {len(vh_set)}), "
          f"new_base={len(nb_lines)} (uniq {len(nb_set)}), "
          f"new_head={len(nh_lines)} (uniq {len(nh_set)})")
    print(f"verified_head vs verified_base: added={len(added_in_vh)}, removed={len(removed_in_vh)}")

    overlap = nb_set & added_in_vh
    print(f"overlap between new_base and added_in_vh: {len(overlap)}")

    expected_union = nb_set | added_in_vh
    exact_set_match = (nh_set == expected_union)
    print(f"new_head == new_base | added_in_vh: {exact_set_match}")
    print(f"len(nb_lines)==229: {len(nb_lines)==229}, len(added_in_vh)==42: {len(added_in_vh)==42}, len(nh_lines)==271: {len(nh_lines)==271}")

    if len(nb_lines) != 229 or len(added_in_vh) != 42 or len(removed_in_vh) != 0 or len(nh_lines) != 271 or len(nh_set) != 271 or not exact_set_match:
        failed = True

    names_list = []
    for idx, line in enumerate(nh_lines):
        obj = json.loads(line.decode("utf-8"))
        names_list.append(obj["name"])

    dup_names = len(names_list) != len(set(names_list))
    is_sorted = (names_list == sorted(names_list))
    print(f"names count={len(names_list)}, duplicates={dup_names}, sorted_by_name={is_sorted}")
    if dup_names or not is_sorted:
        failed = True

    # Also verify working tree file matches NEW_HEAD blob byte-for-byte
    with open(f"{REPO}/formal_lab/ledger.jsonl", "rb") as f:
        wt_bytes = f.read()
    head_bytes = run(["git", "show", f"{NEW_HEAD}:formal_lab/ledger.jsonl"]).stdout
    print(f"working tree ledger matches NEW_HEAD byte-for-byte: {wt_bytes == head_bytes}")
    if wt_bytes != head_bytes:
        failed = True

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
