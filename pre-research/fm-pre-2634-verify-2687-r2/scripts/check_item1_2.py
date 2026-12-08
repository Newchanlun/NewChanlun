#!/usr/bin/env python3
import json
import subprocess
import sys

REPO = "/var/tmp/fm-pre-2634-verify-2687-r2/repo"
OLD_HEAD = "31054bfa06205363ff2f7d9f4ce2d596ac1639a3"
REPAIR = "2e2aa3d70873808439e00b0426b9a399e5fb358b"

old_raw = subprocess.check_output(
    ["git", "-C", REPO, "show", f"{OLD_HEAD}:formal_lab/tools/smallmodel/tower.json"],
    text=True,
)
new_raw = subprocess.check_output(
    ["git", "-C", REPO, "show", f"{REPAIR}:formal_lab/tools/smallmodel/tower.json"],
    text=True,
)

old_data = json.loads(old_raw)
new_data = json.loads(new_raw)

assert isinstance(old_data, list) and isinstance(new_data, list)
assert len(old_data) == len(new_data) == 24, f"len mismatch: {len(old_data)} vs {len(new_data)}"

for idx, (a, b) in enumerate(zip(old_data, new_data)):
    assert "memo" not in a, f"old item {idx} already has memo"
    assert b.get("memo") is True, f"new item {idx} memo is not True: {b.get('memo')}"
    b_copy = dict(b)
    del b_copy["memo"]
    assert a == b_copy, f"item {idx} differs beyond memo: {a} vs {b_copy}"

# Also check line-by-line formatting: only ,"memo":true added before }
old_lines = old_raw.splitlines()
new_lines = new_raw.splitlines()
assert len(old_lines) == len(new_lines)
for i, (ol, nl) in enumerate(zip(old_lines, new_lines), 1):
    if ol == nl:
        continue
    if ol.endswith("},"):
        expected = ol[:-2] + ',"memo":true},'
    elif ol.endswith("}"):
        expected = ol[:-1] + ',"memo":true}'
    else:
        raise AssertionError(f"Unexpected diff at line {i}: {ol} -> {nl}")
    assert nl == expected, f"Line {i} mismatch:\n  got: {nl}\n  exp: {expected}"

print("TOWER_JSON_CHECK_OK: 24 items, strictly +\"memo\":true only")
