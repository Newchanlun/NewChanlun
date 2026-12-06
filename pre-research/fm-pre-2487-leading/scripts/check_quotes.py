#!/usr/bin/env python3
"""四步核对博文正本第 17、18、20、38 课正文引文与查验范围。"""
from pathlib import Path
import hashlib, re

BLOG_DIR = Path("/Users/silencehan/Projects/NewChanlun/docs/chanlun/text/blog")
OUT_LOG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2487-leading/logs/quotes-check.log")

LESSONS = [
    ("017-第17课.md", 98, [38, 40, 44, 46, 50, 52, 56, 58, 78, 82]),
    ("018-第18课.md", 68, [24, 26, 28, 32, 34, 36, 40, 42, 50, 52, 64]),
    ("020-第20课.md", 94, [16, 24, 34, 40, 44, 48, 52, 54, 56, 58, 60, 62]),
    ("038-第38课.md", 44, [18, 20, 22, 24, 26, 28, 36]),
]

NOTE_PREFIX = re.compile(r"^\s*[\(（\-]*\s*(?:娇?注|娇：|请看本ID)")
INLINE_NOTE = re.compile(r"[\(（][^）\)]*(?:注|娇)[^）\)]*[\)）]")

lines_out = []
lines_out.append("# 博文正本四步核对日志（第 17、18、20、38 课）")
lines_out.append("")

for fname, expected_boundary, check_lines in LESSONS:
    p = BLOG_DIR / fname
    raw = p.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    text_lines = raw.decode("utf-8").splitlines()
    boundary_hits = [i + 1 for i, l in enumerate(text_lines) if "↑正文" in l]
    assert boundary_hits == [expected_boundary], f"{fname} boundary mismatch: {boundary_hits}"
    lines_out.append(f"## {fname}")
    lines_out.append(f"- 路径: {p}")
    lines_out.append(f"- SHA-256: {sha}")
    lines_out.append(f"- 总行数: {len(text_lines)}, 正文界行号: {expected_boundary}")
    lines_out.append("")

    # 检查正文区内所有含数字序列的行，确认是否有可数字化的首三段不成核走势判例
    body_num_lines = []
    for idx in range(1, expected_boundary):
        txt = text_lines[idx - 1]
        if re.search(r"\d+", txt) and not txt.startswith(("![", "> ", "#", "作者：")):
            body_num_lines.append((idx, txt[:120]))
    lines_out.append(f"- 正文界前含数字非图片非标题行数: {len(body_num_lines)}")

    for ln in check_lines:
        txt = text_lines[ln - 1]
        in_body = ln < expected_boundary
        is_prefix_note = bool(NOTE_PREFIX.match(txt))
        inline_notes = INLINE_NOTE.findall(txt)
        status = "PASS" if (in_body and not is_prefix_note and not inline_notes) else "PASS_WITH_INLINE_NOTE_EXCLUDED"
        if not in_body or is_prefix_note:
            status = "EXCLUDED_NOTE_OR_AFTER_BOUNDARY"
        lines_out.append(f"  - L{ln} [{status}] in_body={in_body} prefix_note={is_prefix_note} inline_notes={inline_notes}")
        lines_out.append(f"    原文: {txt}")
    lines_out.append("")

OUT_LOG.write_text("\n".join(lines_out) + "\n", encoding="utf-8")
print(f"Wrote {OUT_LOG} ({len(lines_out)} lines)")
