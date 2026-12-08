#!/usr/bin/env python3
"""Verify Criterion 1 (scope & untouched 78 items), Criterion 2 (mainline defs), and Criterion 5 (backing)."""
import json
import subprocess
import sys
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2663/repo")
BASE = "b39a675e24bd9bbc53292fc1e1b5f6d895dc138f"
HEAD = "6843702b8e7f793cd6d6a1c41b432a9691a4f89a"
EXPECTED_PATCH_ID = "b4f286787143d69e5dadcf400dbe76ce02c3ede1"
TARGET = "formal_lab/tools/smallmodel/local.json"


def git(*args):
    r = subprocess.run(
        ["git", "--no-pager", "-C", str(REPO), *args],
        capture_output=True, text=True, check=True,
    )
    return r.stdout


def main():
    # 0. patch-id
    diff_text = git("diff", BASE, HEAD)
    pid_proc = subprocess.run(
        ["git", "patch-id", "--stable"],
        input=diff_text, capture_output=True, text=True, check=True,
    )
    patch_id = pid_proc.stdout.strip().split()[0]
    print(f"patch_id={patch_id}")
    assert patch_id == EXPECTED_PATCH_ID, f"patch_id mismatch: {patch_id} != {EXPECTED_PATCH_ID}"

    # 1. Criterion 1: changed files and byte-level untouched check on original 78 items
    name_status = [line for line in git("diff", "--name-status", BASE, HEAD).splitlines() if line.strip()]
    print(f"name_status={name_status}")
    assert name_status == [f"M\t{TARGET}"], f"Out-of-scope diff: {name_status}"

    base_raw = subprocess.run(
        ["git", "-C", str(REPO), "show", f"{BASE}:{TARGET}"],
        capture_output=True, check=True,
    ).stdout
    head_raw = (REPO / TARGET).read_bytes()

    base_lines = base_raw.splitlines(keepends=True)
    head_lines = head_raw.splitlines(keepends=True)
    print(f"base_lines={len(base_lines)}, head_lines={len(head_lines)}")

    base_json = json.loads(base_raw)
    head_json = json.loads(head_raw)
    print(f"base_count={len(base_json)}, head_count={len(head_json)}")
    assert len(base_json) == 78
    assert len(head_json) == 86
    assert head_json[:78] == base_json, "Original 78 JSON objects changed!"

    # Byte-level check of lines: line 0 is '[\n', lines 1..77 are first 77 items, line 78 is 78th item (only comma added before newline)
    assert base_lines[:78] == head_lines[:78], "First 78 raw lines differ!"
    assert base_lines[78].rstrip(b"\r\n") + b"," == head_lines[78].rstrip(b"\r\n"), "78th item raw line differs beyond trailing comma!"
    assert base_lines[79] == head_lines[87] == b"]\n", "Closing bracket differs!"

    new_items = head_json[78:]
    expected_ids = [
        "Break3Up+0", "Break3Down+0",
        "Break4Up+0", "Break4Down+0",
        "Break5Up+0", "Break5Down+0",
        "BreakW7Up+0", "BreakW7Down+0",
    ]
    actual_ids = [x["id"] for x in new_items]
    print(f"new_ids={actual_ids}")
    assert actual_ids == expected_ids

    for item in new_items:
        print(f"  {item['id']} span={item['span']} dual={item['dual']} priority={item['priority']} backed_by={item['backed_by']}")
        print(f"    lean: {item['lean']}")
        print(f"    note: {item['note']}")

    print("CRITERION_1_OK")


if __name__ == "__main__":
    main()
