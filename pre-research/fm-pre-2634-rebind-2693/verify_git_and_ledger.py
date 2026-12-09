#!/usr/bin/env python3
import json
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-rebind-2693/repo"
VERIFIED_BASE = "e5cc437a8884bdab33d85c76bb1093618b98c27f"
VERIFIED_HEAD = "bd166f9656cf34aabbc1f5b6b175c501b6a3f9d0"
NEW_BASE = "c0247745046a49115e8cd6aee9ac6279c791eead"
NEW_HEAD = "620aabbacf775b91685940280f2e804390a8de30"
EXPECTED_PATCH_ID = "ce5b3bb8a1e2901974ebd8b17e2c4c35aef2cb20"
EXPECTED_LEAN_FILES = [
    "formal_lab/ChanLab/Proved/Tower/WiderConfirm.lean",
    "formal_lab/ChanLab/Proved/Tower/WiderConfirmCases.lean",
    "formal_lab/ChanLabTools/TowerWider.lean",
]
EXPECTED_ALL_FILES = sorted(EXPECTED_LEAN_FILES + ["formal_lab/ledger.jsonl"])


def run_git(args, text=True):
    return subprocess.run(
        ["git", "-C", REPO] + args,
        capture_output=True,
        text=text,
    )


def main():
    failed = False

    print("=== CHECK 1: ANCESTRY & REMOTE MAIN ===")
    pairs = [
        ("verified_base", VERIFIED_BASE, "verified_head", VERIFIED_HEAD),
        ("verified_head", VERIFIED_HEAD, "new_head", NEW_HEAD),
        ("new_base", NEW_BASE, "new_head", NEW_HEAD),
        ("verified_base", VERIFIED_BASE, "new_base", NEW_BASE),
    ]
    for a_name, a_sha, b_name, b_sha in pairs:
        res = run_git(["merge-base", "--is-ancestor", a_sha, b_sha])
        print(f"is-ancestor {a_name}({a_sha[:10]}) -> {b_name}({b_sha[:10]}): rc={res.returncode}")
        if res.returncode != 0:
            failed = True

    ls_res = run_git(["ls-remote", "origin", "refs/heads/main"])
    print(f"ls-remote origin refs/heads/main: rc={ls_res.returncode}, out={ls_res.stdout.strip()!r}")
    remote_main = ls_res.stdout.strip().split()[0] if ls_res.returncode == 0 and ls_res.stdout.strip() else ""
    main_match = (remote_main == NEW_BASE)
    print(f"remote_main == new_base: {main_match} (remote={remote_main}, new_base={NEW_BASE})")
    if not main_match:
        failed = True

    print("\n=== PATCH-ID ===")
    diff_p = subprocess.Popen(["git", "-C", REPO, "diff", NEW_BASE, NEW_HEAD], stdout=subprocess.PIPE)
    pid_p = subprocess.Popen(["git", "patch-id", "--stable"], stdin=diff_p.stdout, stdout=subprocess.PIPE, text=True)
    diff_p.stdout.close()
    pid_out, _ = pid_p.communicate()
    diff_rc = diff_p.wait()
    actual_patch_id = pid_out.strip().split()[0] if pid_out.strip() else ""
    print(f"diff rc={diff_rc}, patch-id rc={pid_p.returncode}, actual={actual_patch_id}, expected={EXPECTED_PATCH_ID}, match={actual_patch_id == EXPECTED_PATCH_ID}")

    print("\n=== CHECK 2: CHANGED FILES & LEAN BLOBS ===")
    diff_names = run_git(["diff", "--name-only", NEW_BASE, NEW_HEAD])
    changed_files = sorted([line for line in diff_names.stdout.splitlines() if line.strip()])
    print(f"diff --name-only rc={diff_names.returncode}, files={changed_files}")
    files_match = (changed_files == EXPECTED_ALL_FILES)
    print(f"changed_files == expected: {files_match}")
    if diff_names.returncode != 0 or not files_match:
        failed = True

    for f in EXPECTED_LEAN_FILES:
        b_old = run_git(["rev-parse", f"{VERIFIED_HEAD}:{f}"])
        b_new = run_git(["rev-parse", f"{NEW_HEAD}:{f}"])
        same = (b_old.returncode == 0 and b_new.returncode == 0 and b_old.stdout.strip() == b_new.stdout.strip())
        print(f"blob {f}: verified_head={b_old.stdout.strip()} new_head={b_new.stdout.strip()} same={same}")
        if not same:
            failed = True

    print("\n=== CHECK 3: LEDGER MERGE ===")
    def get_bytes(rev):
        res = run_git(["show", f"{rev}:formal_lab/ledger.jsonl"], text=False)
        if res.returncode != 0:
            raise RuntimeError(f"git show failed for {rev}")
        return res.stdout

    vb_bytes = get_bytes(VERIFIED_BASE)
    vh_bytes = get_bytes(VERIFIED_HEAD)
    nb_bytes = get_bytes(NEW_BASE)
    nh_bytes = get_bytes(NEW_HEAD)

    ends_single_nl = nh_bytes.endswith(b"\n") and not nh_bytes.endswith(b"\n\n")
    print(f"new_head ledger ends with single newline: {ends_single_nl}")
    if not ends_single_nl:
        failed = True

    def split_lines(raw):
        assert raw.endswith(b"\n"), "missing trailing newline"
        return raw[:-1].split(b"\n")

    vb_lines = split_lines(vb_bytes)
    vh_lines = split_lines(vh_bytes)
    nb_lines = split_lines(nb_bytes)
    nh_lines = split_lines(nh_bytes)

    vb_set = set(vb_lines)
    vh_set = set(vh_lines)
    nb_set = set(nb_lines)
    nh_set = set(nh_lines)

    added_pr = vh_set - vb_set
    removed_pr = vb_set - vh_set
    print(f"counts: vb={len(vb_lines)} vh={len(vh_lines)} nb={len(nb_lines)} nh={len(nh_lines)}")
    print(f"PR diff vs verified_base: added={len(added_pr)}, removed={len(removed_pr)}")

    expected_set = nb_set | added_pr
    exact_union = (nh_set == expected_set) and (len(nh_lines) == 324) and (len(nb_lines) == 283) and (len(added_pr) == 41) and (len(removed_pr) == 0)
    no_dup_lines = (len(nh_lines) == len(nh_set))
    print(f"nb_count==283: {len(nb_lines)==283}, added_pr==41: {len(added_pr)==41}, removed_pr==0: {len(removed_pr)==0}")
    print(f"nh_count==324: {len(nh_lines)==324}, no_dup_lines: {no_dup_lines}, exact_union: {exact_union}")

    names = []
    for idx, line in enumerate(nh_lines):
        obj = json.loads(line.decode("utf-8"))
        names.append(obj["name"])
    unique_names = (len(names) == len(set(names)))
    sorted_names = (names == sorted(names))
    print(f"unique_names: {unique_names}, sorted_by_name: {sorted_names}")

    if not (exact_union and no_dup_lines and unique_names and sorted_names):
        failed = True

    print("\n=== CHECK 5: FORMAL_MATH MDRT ===")
    fm_mdrt = run_git(["diff", "--name-only", "--diff-filter=MDRT", VERIFIED_BASE, NEW_BASE, "--", "formal_math"])
    mdrt_files = [line for line in fm_mdrt.stdout.splitlines() if line.strip()]
    fm_all = run_git(["diff", "--name-status", VERIFIED_BASE, NEW_BASE, "--", "formal_math"])
    print(f"formal_math MDRT rc={fm_mdrt.returncode}, count={len(mdrt_files)}, files={mdrt_files}")
    print(f"formal_math name-status count={len([l for l in fm_all.stdout.splitlines() if l.strip()])}")
    for l in fm_all.stdout.splitlines():
        if l.strip():
            print(f"  {l}")
    if fm_mdrt.returncode != 0 or len(mdrt_files) != 0:
        failed = True

    print(f"\nOVERALL_SCRIPT_STATUS: {'FAIL' if failed else 'PASS'}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
