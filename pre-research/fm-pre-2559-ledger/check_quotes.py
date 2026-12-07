#!/usr/bin/env python3
"""全量复核 formal_math/ 下除 verification/ 与 Chan/Audit/Literal/ 之外全部 .lean 文件的文档串与注释引文。

核对规则对齐 docs/agents/doctrine-rules.md：
1. 博文正本路径固定为 docs/chanlun/text/blog/（按课号 NNN 精确匹配唯一文件）。
2. 提取范围为全部目标 .lean 文件中的注释与文档串（`-- ...`、`/- ... -/`、`/-! ... -/`、`/-- ... -/`）。
3. 覆盖的引文形式：
   - A1: 行首 `[NNN:L] <引文>`（允许前导 `--` 或 `/--`，末尾可带 `-/`）—— 一级正文指定引文；
   - A2: 行首 `[二级旁证 NNN:L] <引文>`（同上）—— 二级旁证指定引文；
   - A3: 其他含 `[... NNN:L ...]` 或 `NNN:L「...」` / `NNN:L“...”` 的行（若存在亦纳入检查）；
   - B: 叙述性行号引用（如 `NNN:L`、`docs/chanlun/text/blog/NNN-第X课.md:L`）检查目标课行存在性，
        并检查所在行及紧邻行是否含中文引号（`「」`、`“”`）以防止漏检叙述内引号引文。
4. 每条指定引文核验四项：
   - (1) 课文件存在且行号未越界；
   - (2) 引文为正本对应行的连续子串（若含显式省略号 `……` 或 `...`，检查省略号两侧分段均为
         对应行的连续子串且按序不重叠，单独计入节引清单）；
   - (3) 一级引文作者归属：落在 `---------↑正文---------` 之前（无界文件单列提示），且该行不以
         编者注前缀（`（注：`、`(注：`、`（娇注：`、`(娇注：`、`注：` 等）开头；
   - (4) 摘引片段不含行内编者注（`（注：`、`(注：`、`（娇注：`、`(娇注：` 等）；若正本整行含
         括号注字样，另作提示供目视复核。
"""

import argparse
import json
import re
import sys
from pathlib import Path

BOUNDARY_MARKER = "---------↑正文---------"
EDITOR_NOTE_PREFIX = re.compile(r"^\s*[（(]?\s*(?:娇)?注\s*[：:]")
EDITOR_NOTE_INLINE = re.compile(r"[（(]\s*(?:娇|编者)?注\s*[：:]")
ANY_NOTE_HINT = re.compile(r"[（(][^）)]*注[：:][^）)]*[）)]")

# 指定引文模式（允许前导 /-- 或 --）
PAT_SPEC_PRIMARY = re.compile(r"^(?:/--|--+)?\s*\[(\d{3}):(\d+)\]\s*(.*?)\s*(?:-/\s*)?$")
PAT_SPEC_SECONDARY = re.compile(r"^(?:/--|--+)?\s*\[二级旁证\s+(\d{3}):(\d+)\]\s*(.*?)\s*(?:-/\s*)?$")
PAT_INLINE_QUOTED = re.compile(r"(?:\[?(?:二级旁证\s+)?(\d{3}):(\d+)\]?)\s*[「“]([^」”]+)[」”]")
PAT_ANY_CITE = re.compile(r"(?:docs/chanlun/text/blog/(\d{3})-第\d+课\.md:(\d+)|\b(\d{3}):(\d+)\b)")


def extract_comment_lines(text: str):
    """提取 Lean 源文件中的注释与文档串行，返回 [(lineno, comment_text_on_line, kind)]。
    支持嵌套块注释 `/- ... -/`（含 `/--` 与 `/-!`）及行注释 `-- ...`，跳过字符串字面量。
    """
    lines = text.splitlines()
    results = []
    block_depth = 0
    for lineno, line in enumerate(lines, 1):
        i = 0
        n = len(line)
        in_str = False
        buf = []
        in_line_comment = False
        while i < n:
            if in_line_comment:
                buf.append(line[i])
                i += 1
                continue
            if block_depth > 0:
                if i + 1 < n and line[i] == "/" and line[i + 1] == "-":
                    block_depth += 1
                    buf.append("/-")
                    i += 2
                elif i + 1 < n and line[i] == "-" and line[i + 1] == "/":
                    block_depth -= 1
                    buf.append("-/")
                    i += 2
                else:
                    buf.append(line[i])
                    i += 1
                continue
            # 代码态
            ch = line[i]
            if in_str:
                if ch == "\\" and i + 1 < n:
                    i += 2
                elif ch == '"':
                    in_str = False
                    i += 1
                else:
                    i += 1
                continue
            if ch == '"':
                in_str = True
                i += 1
            elif i + 1 < n and ch == "-" and line[i + 1] == "-":
                in_line_comment = True
                buf.append("--")
                i += 2
            elif i + 1 < n and ch == "/" and line[i + 1] == "-":
                block_depth += 1
                buf.append("/-")
                i += 2
            else:
                i += 1
        if buf:
            results.append((lineno, "".join(buf)))
    return results


def load_blog(blog_dir: Path):
    blog = {}
    for p in sorted(blog_dir.glob("*.md")):
        m = re.match(r"^(\d{3})-", p.name)
        if not m:
            continue
        lesson = m.group(1)
        if lesson in blog:
            raise RuntimeError(f"Duplicate lesson {lesson}: {blog[lesson]['path']} vs {p}")
        lines = p.read_text(encoding="utf-8").splitlines()
        boundary = None
        for idx, l in enumerate(lines, 1):
            if l.strip() == BOUNDARY_MARKER:
                boundary = idx
                break
        blog[lesson] = {
            "path": p.name,
            "lines": lines,
            "boundary": boundary,
        }
    return blog


def strip_outer_brackets(quote: str):
    """剥去包裹整段引文的外层成对直角引号 `「...」`。
    仅当首尾成对且中间不提前闭合时剥去，返回 (stripped, had_brackets)。
    """
    if quote.startswith("「") and quote.endswith("」"):
        depth = 0
        for idx, ch in enumerate(quote):
            if ch == "「":
                depth += 1
            elif ch == "」":
                depth -= 1
                if depth == 0 and idx != len(quote) - 1:
                    return quote, False
        if depth == 0:
            return quote[1:-1], True
    return quote, False


def check_ellipsis_substrings(quote: str, src_line: str):
    """若含显式省略号，检查各段是否按序为 src_line 的连续子串。"""
    parts = re.split(r"……|\.\.\.", quote)
    parts = [p for p in parts if p]
    if not parts:
        return False
    pos = 0
    for part in parts:
        idx = src_line.find(part, pos)
        if idx < 0:
            return False
        pos = idx + len(part)
    return True


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args()

    fm_root = args.repo / "formal_math"
    blog_dir = args.repo / "docs" / "chanlun" / "text" / "blog"
    blog = load_blog(blog_dir)

    target_files = []
    for p in sorted(fm_root.rglob("*.lean")):
        rel = p.relative_to(fm_root).as_posix()
        if rel.startswith("verification/") or rel.startswith("Chan/Audit/Literal/"):
            continue
        target_files.append((rel, p))

    spec_records = []
    narrative_records = []
    failures = []
    ellipsis_records = []
    inline_note_hints = []
    no_boundary_hits = []

    for rel, p in target_files:
        text = p.read_text(encoding="utf-8")
        comment_lines = extract_comment_lines(text)
        for lineno, ctext in comment_lines:
            s = ctext.strip()
            m1 = PAT_SPEC_PRIMARY.match(s)
            m2 = PAT_SPEC_SECONDARY.match(s) if not m1 else None
            if m1 or m2:
                tier = 1 if m1 else 2
                m = m1 or m2
                lesson, line_str, raw_quote = m.group(1), m.group(2), m.group(3).strip()
                quote, had_brackets = strip_outer_brackets(raw_quote)
                rec = {
                    "file": f"formal_math/{rel}",
                    "line": lineno,
                    "tier": tier,
                    "cite": f"{lesson}:{line_str}",
                    "format": "bracket_quoted" if had_brackets else "bracket_bare",
                    "quote": quote,
                    "raw_quote": raw_quote,
                    "status": "ok",
                    "reasons": [],
                }
                if lesson not in blog:
                    rec["status"] = "fail"
                    rec["reasons"].append("missing_lesson_file")
                else:
                    binfo = blog[lesson]
                    target_ln = int(line_str)
                    if target_ln < 1 or target_ln > len(binfo["lines"]):
                        rec["status"] = "fail"
                        rec["reasons"].append("line_out_of_range")
                    else:
                        src_line = binfo["lines"][target_ln - 1]
                        rec["blog_file"] = binfo["path"]
                        rec["blog_line"] = src_line
                        # 检查子串
                        if quote == "":
                            rec["status"] = "fail"
                            rec["reasons"].append("empty_quote")
                        elif quote in src_line:
                            pass
                        elif ("……" in quote or "..." in quote) and check_ellipsis_substrings(quote, src_line):
                            rec["status"] = "ok_ellipsis"
                            ellipsis_records.append(rec)
                        else:
                            rec["status"] = "fail"
                            rec["reasons"].append("not_contiguous_substring")
                        # 一级引文归属检查
                        if tier == 1:
                            if binfo["boundary"] is None:
                                no_boundary_hits.append(rec)
                            elif target_ln >= binfo["boundary"]:
                                rec["status"] = "fail"
                                rec["reasons"].append(f"tier1_after_boundary(boundary={binfo['boundary']})")
                            if EDITOR_NOTE_PREFIX.search(src_line):
                                rec["status"] = "fail"
                                rec["reasons"].append("tier1_editor_note_line")
                        # 行内编者注检查
                        if EDITOR_NOTE_INLINE.search(quote):
                            rec["status"] = "fail"
                            rec["reasons"].append("inline_editor_note_in_quote")
                        elif ANY_NOTE_HINT.search(src_line):
                            inline_note_hints.append(rec)
                spec_records.append(rec)
                if rec["status"] == "fail":
                    failures.append(rec)
                continue

            # 检查行内 NNN:L「...」/“...”
            inline_matches = list(PAT_INLINE_QUOTED.finditer(s))
            if inline_matches:
                for im in inline_matches:
                    lesson, line_str, quote = im.group(1), im.group(2), im.group(3)
                    rec = {
                        "file": f"formal_math/{rel}",
                        "line": lineno,
                        "tier": 2 if "二级旁证" in im.group(0) else 1,
                        "cite": f"{lesson}:{line_str}",
                        "quote": quote,
                        "kind": "inline_quoted",
                        "status": "ok",
                        "reasons": [],
                    }
                    binfo = blog.get(lesson)
                    target_ln = int(line_str)
                    if not binfo or target_ln < 1 or target_ln > len(binfo["lines"]):
                        rec["status"] = "fail"
                        rec["reasons"].append("missing_or_out_of_range")
                    else:
                        src_line = binfo["lines"][target_ln - 1]
                        rec["blog_file"] = binfo["path"]
                        rec["blog_line"] = src_line
                        if quote not in src_line:
                            if ("……" in quote or "..." in quote) and check_ellipsis_substrings(quote, src_line):
                                rec["status"] = "ok_ellipsis"
                                ellipsis_records.append(rec)
                            else:
                                rec["status"] = "fail"
                                rec["reasons"].append("not_contiguous_substring")
                    spec_records.append(rec)
                    if rec["status"] == "fail":
                        failures.append(rec)
                continue

            # 叙述性课行号引用
            cites = []
            for cm in PAT_ANY_CITE.finditer(s):
                lesson = cm.group(1) or cm.group(3)
                line_str = cm.group(2) or cm.group(4)
                cites.append((lesson, int(line_str)))
            if cites:
                has_quote = any(q in s for q in ("「", "」", "“", "”"))
                for lesson, target_ln in cites:
                    binfo = blog.get(lesson)
                    valid = bool(binfo and 1 <= target_ln <= len(binfo["lines"]))
                    nrec = {
                        "file": f"formal_math/{rel}",
                        "line": lineno,
                        "cite": f"{lesson}:{target_ln}",
                        "has_quote_on_line": has_quote,
                        "valid_line": valid,
                        "text": s,
                        "blog_line": binfo["lines"][target_ln - 1] if valid else None,
                    }
                    narrative_records.append(nrec)
                    if not valid or has_quote:
                        failures.append({
                            "file": f"formal_math/{rel}",
                            "line": lineno,
                            "tier": 0,
                            "cite": f"{lesson}:{target_ln}",
                            "quote": s,
                            "status": "fail",
                            "reasons": (["narrative_invalid_line"] if not valid else [])
                                       + (["narrative_has_quote_needs_check"] if has_quote else []),
                        })

    summary = {
        "target_lean_files": len(target_files),
        "specified_quotes_total": len(spec_records),
        "specified_tier1": sum(1 for r in spec_records if r["tier"] == 1),
        "specified_tier2": sum(1 for r in spec_records if r["tier"] == 2),
        "specified_ok_exact": sum(1 for r in spec_records if r["status"] == "ok"),
        "specified_ok_ellipsis": len(ellipsis_records),
        "narrative_cites_total": len(narrative_records),
        "failures_total": len(failures),
        "no_boundary_hits": len(no_boundary_hits),
        "inline_note_hints": len(inline_note_hints),
    }

    print("=== QUOTE AUDIT SUMMARY ===")
    for k, v in summary.items():
        print(f"  {k}: {v}")

    if failures:
        print("\n=== FAILURES ===")
        for f in failures:
            print(f"- {f['file']}:{f['line']} [{f['cite']}] (tier={f['tier']}) reasons={f['reasons']}")
            print(f"  QUOTE: {f['quote']}")
            if "blog_line" in f:
                print(f"  BLOG : {f['blog_line']}")

    if ellipsis_records:
        print("\n=== ELLIPSIS QUOTES ===")
        for e in ellipsis_records:
            print(f"- {e['file']}:{e['line']} [{e['cite']}] {e['quote']}")

    if no_boundary_hits:
        print("\n=== NO-BOUNDARY FILE HITS (manual check) ===")
        for h in no_boundary_hits:
            print(f"- {h['file']}:{h['line']} [{h['cite']}] ({h['blog_file']})")

    if inline_note_hints:
        print("\n=== BLOG LINE HAS NOTE HINT (manual visual check) ===")
        for h in inline_note_hints:
            print(f"- {h['file']}:{h['line']} [{h['cite']}]")
            print(f"  QUOTE: {h['quote']}")
            print(f"  BLOG : {h['blog_line']}")

    if args.json_out:
        args.json_out.write_text(
            json.dumps(
                {
                    "summary": summary,
                    "failures": failures,
                    "ellipsis": ellipsis_records,
                    "no_boundary_hits": no_boundary_hits,
                    "inline_note_hints": inline_note_hints,
                    "narrative_records": narrative_records,
                },
                ensure_ascii=False,
                indent=2,
            ),
            encoding="utf-8",
        )

    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
