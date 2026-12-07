#!/usr/bin/env python3
"""Verify only B-7 and B-27 changed in HISTORY.md and formalization.yaml."""
import subprocess
import sys
from pathlib import Path
import yaml

sys.path.insert(0, str(Path(__file__).resolve().parent))
import update_ledgers as ul

repo = Path(sys.argv[1])
base_sha = sys.argv[2]

old_hist = subprocess.check_output(
    ["git", "-C", str(repo), "show", f"{base_sha}:formal_math/HISTORY.md"]
).decode("utf-8").splitlines()
new_hist = (repo / "formal_math" / "HISTORY.md").read_text(encoding="utf-8").splitlines()

assert len(old_hist) == len(new_hist), f"HISTORY line count changed: {len(old_hist)} -> {len(new_hist)}"
changed_lines = [i + 1 for i, (a, b) in enumerate(zip(old_hist, new_hist)) if a != b]
print(f"HISTORY_CHANGED_LINES={changed_lines}")
assert len(changed_lines) == 2, f"Expected 2 changed lines in HISTORY.md, got {changed_lines}"
assert new_hist[changed_lines[0] - 1].startswith("- **B-7**（#2323，#2559、#2558、#2560、#2557、#2596 修订）：")
assert new_hist[changed_lines[1] - 1].startswith("- **B-27**（#2323，#2596 修订）：")

old_yml = yaml.safe_load(
    subprocess.check_output(
        ["git", "-C", str(repo), "show", f"{base_sha}:formal_math/formalization.yaml"]
    ).decode("utf-8")
)
new_yml = yaml.safe_load((repo / "formal_math" / "formalization.yaml").read_text(encoding="utf-8"))
assert len(old_yml) == len(new_yml)

changed_ids = []
for a, b in zip(old_yml, new_yml):
    assert a["id"] == b["id"]
    if a != b:
        changed_ids.append(a["id"])
        diff_keys = sorted(k for k in set(a) | set(b) if a.get(k) != b.get(k))
        print(f"YAML_CHANGED {a['id']}: keys={diff_keys}")
        if a["id"] == "B-7":
            assert diff_keys == ["history_revision"]
            assert b["history_revision"] == a["history_revision"] + ul.B7_APPEND
        elif a["id"] == "B-27":
            assert diff_keys == ["history_revision", "target_modules"]
            idx = a["target_modules"].index("Chan.Defs.Signal.Rhythm")
            expected_mods = list(a["target_modules"])
            expected_mods.insert(idx + 1, "Chan.Defs.Signal.RhythmTimeline")
            assert b["target_modules"] == expected_mods
            anchor = "三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。"
            assert b["history_revision"] == a["history_revision"].replace(anchor, anchor + ul.B27_INSERT, 1)
        else:
            raise AssertionError(f"Unexpected changed id: {a['id']}")

assert changed_ids == ["B-7", "B-27"], f"Unexpected changed_ids: {changed_ids}"
print("VERIFY_LEDGERS_OK")
