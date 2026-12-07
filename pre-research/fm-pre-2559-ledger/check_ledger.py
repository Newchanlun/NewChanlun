#!/usr/bin/env python3
"""核验 formalization.yaml 与 HISTORY.md 的结构、四个状态字段与 history_revision 逐条一致性。"""

import argparse
import re
import subprocess
import sys
from pathlib import Path
import yaml

STATE_FIELDS = ("disposition", "delivery_state", "audit_status", "target_audit_status")


def norm(s: str) -> str:
    return s.replace("`", "").replace("**", "")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--base", default="main")
    args = parser.parse_args()

    base_yaml_bytes = subprocess.check_output(
        ["git", "-C", str(args.repo), "show", f"{args.base}:formal_math/formalization.yaml"]
    )
    base_groups = yaml.safe_load(base_yaml_bytes.decode("utf-8"))
    cur_groups = yaml.safe_load((args.repo / "formal_math/formalization.yaml").read_text(encoding="utf-8"))

    assert isinstance(cur_groups, list), "formalization.yaml 顶层不是列表"
    assert len(cur_groups) == 46, f"期望 46 条，实得 {len(cur_groups)}"
    assert len(base_groups) == 46, f"基线期望 46 条，实得 {len(base_groups)}"

    base_by_id = {g["id"]: g for g in base_groups}
    cur_by_id = {g["id"]: g for g in cur_groups}
    assert list(base_by_id.keys()) == list(cur_by_id.keys()), "条目 ID 顺序或集合发生变化"

    state_diffs = []
    changed_hr = []
    for gid in base_by_id:
        bg, cg = base_by_id[gid], cur_by_id[gid]
        for f in STATE_FIELDS:
            if bg.get(f) != cg.get(f):
                state_diffs.append((gid, f, bg.get(f), cg.get(f)))
        if bg.get("history_revision") != cg.get("history_revision"):
            changed_hr.append(gid)

    assert not state_diffs, f"四个状态字段有变化: {state_diffs}"

    hist_lines = (args.repo / "formal_math/HISTORY.md").read_text(encoding="utf-8").splitlines()
    hist_map = {}
    for ln, line in enumerate(hist_lines, 1):
        m = re.match(r"^- \*\*(B-\d+)\*\*（([^）]+)）：(.*)$", line)
        if m:
            hist_map[m.group(1)] = (ln, m.group(2), m.group(3))

    non_null = 0
    mismatches = []
    for g in cur_groups:
        gid = g["id"]
        hr = g.get("history_revision")
        if hr is not None:
            non_null += 1
            if gid not in hist_map:
                mismatches.append((gid, "missing_in_HISTORY.md"))
            else:
                if norm(hr) != norm(hist_map[gid][2]):
                    mismatches.append((gid, "text_mismatch"))
        elif gid in hist_map:
            mismatches.append((gid, "extra_in_HISTORY.md"))

    assert not mismatches, f"history_revision 与 HISTORY.md 不一致: {mismatches}"
    print(f"OK: groups=46, state_fields_identical=True, non_null_history_revision={non_null}, mismatches=0, changed_history_revision={changed_hr}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
