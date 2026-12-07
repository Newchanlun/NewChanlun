#!/usr/bin/env python3
"""Verify that all 253 source declarations in verify-pairs.txt have explicit name-to-name
destinations in the PR body mapping tables, and check formatting rules (no dashes/emoji,
trailing newline, final model line)."""
import re
import sys
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2557-rework")
PAIRS_FILE = BASE / "build/verify-pairs.txt"
PR_FILE = BASE / "pr-body-new.md"

body = PR_FILE.read_text(encoding="utf-8")

# 1. Check formatting rules
assert body.endswith("\n"), "PR body must end with a newline"
lines = body.splitlines()
assert lines[-1] == "作者模型：gemini-4-neon。", f"Unexpected last line: {lines[-1]!r}"
for ch in ["—", "–", "―"]:
    assert ch not in body, f"Prohibited dash {ch!r} found in PR body"

# Extract only the mapping section
start_idx = body.index("## 材料逐文件逐条去向表与新旧名对照")
end_idx = body.index("## 去重清单")
mapping_sec = body[start_idx:end_idx]

# Check every single one of the 253 pairs
pairs = []
for raw in PAIRS_FILE.read_text(encoding="utf-8").splitlines():
    src_f, src_line, src_full, kind, dst_f, dst_line, dst_full = raw.split("\t")
    pairs.append((src_f, int(src_line), src_full, kind, dst_f, int(dst_line), dst_full))

assert len(pairs) == 253, f"Expected 253 pairs, got {len(pairs)}"

# Build table rows from mapping section
table_rows = [l for l in mapping_sec.splitlines() if l.startswith("|") and not l.startswith("|---")]

missing = []
for src_f, src_line, src_full, kind, dst_f, dst_line, dst_full in pairs:
    # Determine expected source token and destination token
    # dst short/rel name
    dst_short = dst_full.split(".")[-1]
    # For Paper.X or Ties.X or Paper.PullbackRegression.X in Closeout2322Regressions
    dst_rel = dst_full
    for pref in [
        "ChanTest.Closeout2322Regressions.",
        "ChanTest.Closeout2320Regressions.",
        "ChanTest.Closeout2321Regressions.",
    ]:
        if dst_full.startswith(pref):
            dst_rel = dst_full[len(pref):]
            break

    src_short = src_full.split(".")[-1]
    src_rel = src_full
    for pref in ["Audit2322.", "AuditRegression.", "Regression."]:
        if src_full.startswith(pref):
            src_rel = src_full[len(pref):]
            break

    # Find matching row in table_rows
    matched = False
    for row in table_rows:
        cols = [c.strip() for c in row.strip("|").split("|")]
        if len(cols) < 3:
            continue
        if src_f == "2321/Fm10dRegression.lean":
            # cols: [原文件行号与原名, 主干文件, 新声明名]
            line_ok = f"第 {src_line} 行" in cols[0]
            name_ok = True if src_short.startswith("匿名") else (f"`{src_full}`" in cols[0] or f"`{src_short}`" in cols[0])
            dst_ok = f"`{dst_full}`" in cols[2]
            if line_ok and name_ok and dst_ok:
                matched = True
                break
        elif src_f in ("2320/Regressions.lean", "2321/Regression.lean"):
            # cols: [原声明名, 历史见证, 新声明名, 备注]
            if f"`{src_rel}`" in cols[0] and f"`{dst_rel}`" in cols[2]:
                matched = True
                break
        elif src_f == "2322/Regression.lean":
            # cols: [原声明名, 历史见证, 主干新声明名, 备注]
            if src_short.startswith("匿名"):
                src_ok = f"第 {src_line} 行" in cols[0]
            else:
                src_ok = f"`{src_rel}`" in cols[0]
            dst_ok = f"`{dst_rel}`" in cols[2] or (
                src_rel == dst_rel
                and (
                    (dst_rel.startswith("Paper.") and "`ChanTest.Closeout2322Regressions.Paper.*`" in cols[2])
                    or (dst_rel.startswith("Ties.") and "`ChanTest.Closeout2322Regressions.Ties.*`" in cols[2])
                )
            )
            if src_ok and dst_ok:
                matched = True
                break
        else:
            # 4-col tables: [源文件, 原声明名, 去向, 说明]
            if src_short.startswith("匿名"):
                src_ok = f"第 {src_line} 行" in cols[1]
            else:
                src_ok = f"`{src_full}`" in cols[1]
            dst_ok = f"`{dst_full}`" in cols[2]
            if src_ok and dst_ok:
                matched = True
                break
    if not matched:
        missing.append((src_f, src_line, src_full, kind, dst_full))

print(f"Total source declarations checked: {len(pairs)}")
print(f"Missing in PR mapping tables: {len(missing)}")
for m in missing:
    print("  MISSING:", m)

if missing:
    sys.exit(1)
print("ALL 253 SOURCE DECLARATIONS MATCHED NAME-TO-NAME IN PR BODY.")
