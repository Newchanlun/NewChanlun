#!/usr/bin/env python3
"""独立核对阻断项 8：对比 base_sha 与 head_sha 的 sm.py table --space zigzag --len 6 产出。"""

import json
from pathlib import Path
import sys


def strip_allowed_header_diffs(header: dict) -> dict:
    cleaned = {k: v for k, v in header.items() if k not in ("main_commit", "vocab_sha256", "evidence")}
    cols = []
    for c in header["columns"]:
        cols.append({k: v for k, v in c.items() if k not in ("backed", "backed_by")})
    cleaned["columns"] = cols
    return cleaned


def main():
    base_path = Path(sys.argv[1])
    head_path = Path(sys.argv[2])

    base_lines = base_path.read_bytes().splitlines()
    head_lines = head_path.read_bytes().splitlines()

    base_header = json.loads(base_lines[0])
    head_header = json.loads(head_lines[0])
    base_rows = base_lines[1:]
    head_rows = head_lines[1:]

    print(f"base_sha 总行数={len(base_lines)}（表头 1 + 数据行 {len(base_rows)}），row_count={base_header['row_count']}，evidence={base_header['evidence']}")
    print(f"head_sha 总行数={len(head_lines)}（表头 1 + 数据行 {len(head_rows)}），row_count={head_header['row_count']}，evidence={head_header['evidence']}")

    assert len(head_rows) == 3618, f"head_sha 数据行数不是 3618：{len(head_rows)}"
    assert len(base_rows) == 3618, f"base_sha 数据行数不是 3618：{len(base_rows)}"

    # 对比允许变化之外的表头字段
    base_clean = strip_allowed_header_diffs(base_header)
    head_clean = strip_allowed_header_diffs(head_header)
    assert base_clean == head_clean, "表头在允许变化字段之外存在差异"

    # 打印具体变化的背书列
    changed_cols = []
    for bc, hc in zip(base_header["columns"], head_header["columns"], strict=True):
        if bc != hc:
            changed_cols.append((hc["id"], bc["backed"], hc["backed"], bc["backed_by"], hc["backed_by"]))
    print(f"表头词汇列背书变化数：{len(changed_cols)}")
    for item in changed_cols:
        print(f"  {item[0]}: backed {item[1]} -> {item[2]}, backed_by '{item[3]}' -> '{item[4]}'")

    # 逐行逐字节对比全部 3,618 条数据行
    diffs = []
    for idx, (bl, hl) in enumerate(zip(base_rows, head_rows, strict=True), start=1):
        if bl != hl:
            diffs.append(idx)
    print(f"数据行逐字节差异数：{len(diffs)}")
    assert len(diffs) == 0, f"存在数据行差异，首处行号：{diffs[0]}"
    print("ITEM8 TABLE COMPARISON: PASS")


if __name__ == "__main__":
    main()
