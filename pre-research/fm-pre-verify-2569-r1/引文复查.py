#!/usr/bin/env python3
"""核对 formalization.yaml、HISTORY.md 与 Chan/Audit/Literal/ 的状态、一致性与博文正本引文。"""
import argparse
import glob
import json
import re
import subprocess
import sys
from pathlib import Path
import yaml


def load_blog_lines(repo: Path):
    blog = {}
    for p in sorted((repo / "docs/chanlun/text/blog").glob("*.md")):
        m = re.match(r"^(\d{3})-", p.name)
        if not m:
            continue
        lesson = m.group(1)
        lines = p.read_text(encoding="utf-8").splitlines()
        blog[lesson] = lines
    return blog


def strip_md(s: str) -> str:
    return s.replace("`", "").replace("**", "")


def check_sub(blog, lesson: str, line_no: int, quote: str):
    if lesson not in blog:
        return False, f"课号 {lesson} 不存在"
    lines = blog[lesson]
    if line_no < 1 or line_no > len(lines):
        return False, f"{lesson}:{line_no} 越界（共 {len(lines)} 行）"
    raw = lines[line_no - 1]
    if quote in raw:
        return True, "ok"
    return False, f"{lesson}:{line_no} 非连续子串：{quote!r}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--base-commit", default="origin/main")
    ap.add_argument("--expected-changed-audit", default="B-2,B-3,B-9,B-23,B-36,B-38,B-42")
    ap.add_argument("--baseline-only", action="store_true")
    args = ap.parse_args()

    repo = args.repo
    blog = load_blog_lines(repo)
    fy_path = repo / "formal_math/formalization.yaml"
    hist_path = repo / "formal_math/HISTORY.md"
    fy = yaml.safe_load(fy_path.read_text(encoding="utf-8"))
    hist_lines = hist_path.read_text(encoding="utf-8").splitlines()

    errors = []

    # 1. 条数与状态核对
    if len(fy) != 46:
        errors.append(f"formalization.yaml 条数为 {len(fy)}，应为 46")

    base_fy_raw = subprocess.check_output(
        ["git", "-C", str(repo), "show", f"{args.base_commit}:formal_math/formalization.yaml"],
        text=True,
    )
    base_fy = yaml.safe_load(base_fy_raw)
    base_by_id = {e["id"]: e for e in base_fy}
    cur_by_id = {e["id"]: e for e in fy}

    if list(base_by_id.keys()) != list(cur_by_id.keys()):
        errors.append("formalization.yaml 条目 id 列表或顺序相对基线发生变化")

    expected_changed = set() if args.baseline_only else set(args.expected_changed_audit.split(","))
    status_fields = ("disposition", "delivery_state", "audit_status", "target_audit_status")
    changed_audit = []
    for eid, cur in cur_by_id.items():
        base = base_by_id[eid]
        for f in status_fields:
            if cur.get(f) != base.get(f):
                if f == "audit_status" and eid in expected_changed and base.get(f) is None and cur.get(f) == "已否证":
                    changed_audit.append(eid)
                else:
                    errors.append(f"状态字段异常变化：{eid}.{f}: {base.get(f)!r} -> {cur.get(f)!r}")

    if not args.baseline_only and set(changed_audit) != expected_changed:
        errors.append(f"实际改为「已否证」的组为 {sorted(changed_audit)}，应为 {sorted(expected_changed)}")

    # 2. history_revision 与 HISTORY.md 逐条一致
    hist_map = {}
    for line in hist_lines:
        m = re.match(r"^- \*\*([A-Z]+-\d+)\*\*（[^）]+）：(.*)$", line)
        if m:
            hist_map[m.group(1)] = m.group(2)

    sync_count = 0
    for e in fy:
        eid = e["id"]
        hr = e.get("history_revision")
        if hr is None:
            if eid in hist_map:
                errors.append(f"HISTORY.md 多出条文：{eid}")
        else:
            if eid not in hist_map:
                errors.append(f"HISTORY.md 缺少条文：{eid}")
            elif strip_md(hr) != strip_md(hist_map[eid]):
                errors.append(f"history_revision 与 HISTORY.md 不一致：{eid}")
            else:
                sync_count += 1

    # 3. formalization.yaml 全部 quote 字段核对
    yaml_quote_total = 0
    yaml_quote_fail = 0
    for e in fy:
        eid = e["id"]
        for c in e.get("citations") or []:
            cite = str(c["cite"])
            quote = c["quote"]
            m = re.fullmatch(r"(\d{3}):(\d+)", cite)
            yaml_quote_total += 1
            if not m:
                yaml_quote_fail += 1
                errors.append(f"YAML {eid} cite 格式非 NNN:L：{cite!r}")
                continue
            ok, msg = check_sub(blog, m.group(1), int(m.group(2)), quote)
            if not ok:
                yaml_quote_fail += 1
                errors.append(f"YAML {eid} {msg}")

    # 4. Chan/Audit/Literal/ 四个文件全部带课行号指定引文核对
    lit_dir = repo / "formal_math/Chan/Audit/Literal"
    lit_files = sorted(lit_dir.glob("*.lean"))
    explicit_cite_pat = re.compile(r"引文：(?:\[[^\]]+\]\s*)*\[(\d{3}):(\d+)\]「([^「」\n]+)」")
    lit_quote_total = 0
    lit_quote_fail = 0
    for lf in lit_files:
        text = lf.read_text(encoding="utf-8")
        for idx, line in enumerate(text.splitlines(), 1):
            for m in explicit_cite_pat.finditer(line):
                lit_quote_total += 1
                ok, msg = check_sub(blog, m.group(1), int(m.group(2)), m.group(3))
                if not ok:
                    lit_quote_fail += 1
                    errors.append(f"{lf.name}:{idx} {msg}")

    # 5. 台账与文档串叙述里带课行号、放在引号内的文字核对
    # 覆盖形式：077:40「…」 / `077:40`“…” / 第 108 课正文第 18 行的「…」
    narr_pat1 = re.compile(r"`?(\d{3}):(\d+)`?\s*(?:的)?\s*([「“])([^「」“”\n]+)[」”]")
    narr_pat2 = re.compile(r"第\s*(\d+)\s*课正文第\s*(\d+)\s*行的\s*([「“])([^「」“”\n]+)[」”]")

    narr_total = 0
    narr_fail = 0

    def scan_narrative(source_label: str, text: str):
        nonlocal narr_total, narr_fail
        for idx, line in enumerate(text.splitlines(), 1):
            if "引文：" in line:
                continue
            for m in narr_pat1.finditer(line):
                narr_total += 1
                ok, msg = check_sub(blog, m.group(1), int(m.group(2)), m.group(4))
                if not ok:
                    narr_fail += 1
                    errors.append(f"叙述引号 {source_label}:{idx} {msg}")
            for m in narr_pat2.finditer(line):
                narr_total += 1
                lesson = f"{int(m.group(1)):03d}"
                ok, msg = check_sub(blog, lesson, int(m.group(2)), m.group(4))
                if not ok:
                    narr_fail += 1
                    errors.append(f"叙述引号 {source_label}:{idx} {msg}")

    for lf in lit_files:
        scan_narrative(lf.name, lf.read_text(encoding="utf-8"))
    scan_narrative("HISTORY.md", hist_path.read_text(encoding="utf-8"))
    for e in fy:
        for field in ("title", "exact_proposition", "history_revision"):
            val = e.get(field)
            if isinstance(val, str):
                scan_narrative(f"formalization.yaml:{e['id']}.{field}", val)

    summary = {
        "yaml_entries": len(fy),
        "changed_audit_status": sorted(changed_audit),
        "history_sync_count": sync_count,
        "yaml_quote_total": yaml_quote_total,
        "yaml_quote_fail": yaml_quote_fail,
        "literal_explicit_quote_total": lit_quote_total,
        "literal_explicit_quote_fail": lit_quote_fail,
        "narrative_quote_total": narr_total,
        "narrative_quote_fail": narr_fail,
        "error_count": len(errors),
    }
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    if errors:
        print("\nERRORS:")
        for err in errors:
            print(" -", err)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
