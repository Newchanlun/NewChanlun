#!/usr/bin/env python3
"""核验 PR #2665 重绑定后的 formal_lab/ledger.jsonl。"""

import json
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-rebind-2665/repo"
VERIFIED_HEAD = "1c3c711ff5284e4aac03405b0d32e914f3c51709"
NEW_BASE = "fab255327932ae0df0fc1a72d2d60ed19b86da2b"
NEW_HEAD = "6791ac5798a6eeb72720beafa5fb1c03445d801e"

MANUAL = ("name", "topic", "source", "search_bound", "note")
COMPUTED = (
    "kind", "module", "statement_hash", "refs_locked", "refs_unlocked",
    "refs_local", "pure", "axioms", "base_commit", "stale",
)
ALL_KEYS = MANUAL + COMPUTED


def git_show(rev, path):
    out = subprocess.check_output(
        ["git", "-C", REPO, "show", f"{rev}:{path}"],
    )
    return out.decode("utf-8")


def parse_ledger(text, label):
    lines = text.splitlines()
    rows = {}
    order = []
    key_order_issues = []
    encoding_issues = []
    if not text.endswith("\n"):
        encoding_issues.append(f"{label}: missing trailing newline")
    if "\r" in text:
        encoding_issues.append(f"{label}: contains CR")
    for idx, line in enumerate(lines, 1):
        pairs = json.loads(line, object_pairs_hook=list)
        keys = [k for k, _ in pairs]
        if len(keys) != len(set(keys)):
            key_order_issues.append(f"{label}:{idx}: duplicate keys")
        if tuple(keys) != ALL_KEYS:
            key_order_issues.append(f"{label}:{idx}: key order mismatch: {keys}")
        obj = dict(pairs)
        packed = json.dumps(
            {k: obj[k] for k in ALL_KEYS},
            ensure_ascii=False,
            separators=(",", ":"),
            allow_nan=False,
        )
        if packed != line:
            encoding_issues.append(f"{label}:{idx}: canonical json mismatch for {obj.get('name')}")
        name = obj["name"]
        if name in rows:
            raise ValueError(f"{label}:{idx}: duplicate name {name}")
        rows[name] = (line, obj)
        order.append(name)
    sorted_ok = (order == sorted(order))
    return rows, order, sorted_ok, key_order_issues, encoding_issues


def is_ancestor(anc, desc):
    r = subprocess.run(
        ["git", "-C", REPO, "merge-base", "--is-ancestor", anc, desc],
        check=False,
    )
    return r.returncode == 0


def main():
    vh_text = git_show(VERIFIED_HEAD, "formal_lab/ledger.jsonl")
    nb_text = git_show(NEW_BASE, "formal_lab/ledger.jsonl")
    nh_text = git_show(NEW_HEAD, "formal_lab/ledger.jsonl")

    vh_rows, _, _, _, _ = parse_ledger(vh_text, "verified_head")
    nb_rows, _, _, _, _ = parse_ledger(nb_text, "new_base")
    nh_rows, nh_order, nh_sorted, nh_key_issues, nh_enc_issues = parse_ledger(nh_text, "new_head")

    print(f"counts: verified_head={len(vh_rows)}, new_base={len(nb_rows)}, new_head={len(nh_rows)}")

    errors = []

    # 1. 行集合等于 new_base（176 行）
    if set(nh_rows) != set(nb_rows) or len(nh_rows) != 176:
        errors.append(f"row set mismatch vs new_base: only_nh={set(nh_rows)-set(nb_rows)}, only_nb={set(nb_rows)-set(nh_rows)}")
    else:
        print("check_row_set_eq_new_base_176: OK")

    # 2. 每一行的手填字段与 new_base 逐字节相同
    manual_diffs = []
    for name in sorted(nh_rows):
        nh_obj = nh_rows[name][1]
        nb_obj = nb_rows[name][1]
        for k in MANUAL:
            nh_v = json.dumps(nh_obj[k], ensure_ascii=False).encode("utf-8")
            nb_v = json.dumps(nb_obj[k], ensure_ascii=False).encode("utf-8")
            if nh_v != nb_v:
                manual_diffs.append((name, k, nb_obj[k], nh_obj[k]))
    if manual_diffs:
        errors.append(f"manual field diffs ({len(manual_diffs)}): {manual_diffs[:5]}")
    else:
        print("check_manual_fields_vs_new_base: OK (all 176 rows byte-identical)")

    # 3. 原有 142 行的全部字段与 verified_head 对应行逐字节相同（base_commit 可不同但需记录并核验祖先）
    orig_names = sorted(vh_rows)
    if len(orig_names) != 142:
        errors.append(f"expected 142 original rows in verified_head, got {len(orig_names)}")
    non_bc_diffs = []
    bc_diffs = []
    for name in orig_names:
        if name not in nh_rows:
            errors.append(f"original row missing in new_head: {name}")
            continue
        vh_line, vh_obj = vh_rows[name]
        nh_line, nh_obj = nh_rows[name]
        if vh_line == nh_line:
            continue
        for k in ALL_KEYS:
            v1 = json.dumps(vh_obj[k], ensure_ascii=False).encode("utf-8")
            v2 = json.dumps(nh_obj[k], ensure_ascii=False).encode("utf-8")
            if v1 != v2:
                if k == "base_commit":
                    anc_ok = is_ancestor(nh_obj[k], NEW_HEAD)
                    bc_diffs.append((name, vh_obj[k], nh_obj[k], anc_ok))
                else:
                    non_bc_diffs.append((name, k, vh_obj[k], nh_obj[k]))
    if non_bc_diffs:
        errors.append(f"original 142 non-base_commit diffs ({len(non_bc_diffs)}): {non_bc_diffs[:5]}")
    else:
        print(f"check_original_142_non_base_commit: OK (0 diffs)")
    print(f"original_142_base_commit_diffs: {len(bc_diffs)}")
    if bc_diffs:
        bad_anc = [x for x in bc_diffs if not x[3]]
        print(f"  sample: {bc_diffs[0]}")
        unique_pairs = sorted(set((x[1], x[2], x[3]) for x in bc_diffs))
        print(f"  unique (old, new, is_ancestor_of_new_head): {unique_pairs}")
        if bad_anc:
            errors.append(f"base_commit not ancestor of new_head: {bad_anc[:5]}")

    # 4. 34 行 Tower 条目核对
    tower_names = sorted(set(nh_rows) - set(vh_rows))
    print(f"new_rows_count: {len(tower_names)}")
    non_tower = [n for n in tower_names if nh_rows[n][1]["topic"] != "Tower"]
    if len(tower_names) != 34 or non_tower:
        errors.append(f"expected 34 Tower rows, got {len(tower_names)}, non_tower={non_tower}")
    else:
        print("check_34_tower_rows: OK")

    # 5. 排序、键序、编码规范
    if not nh_sorted:
        errors.append("new_head ledger is not sorted by name")
    else:
        print("check_sorted_by_name: OK")
    if nh_key_issues:
        errors.append(f"key order issues: {nh_key_issues[:5]}")
    else:
        print("check_key_order: OK")
    if nh_enc_issues:
        errors.append(f"encoding issues: {nh_enc_issues[:5]}")
    else:
        print("check_canonical_encoding: OK")

    if errors:
        print("STATIC_LEDGER_CHECK: FAIL")
        for e in errors:
            print("  ERROR:", e)
        sys.exit(1)
    else:
        print("STATIC_LEDGER_CHECK: PASS")


if __name__ == "__main__":
    main()
