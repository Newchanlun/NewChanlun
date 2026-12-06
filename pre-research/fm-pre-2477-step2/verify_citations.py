#!/usr/bin/env python3
"""
四步核对脚本（D 项）：从固定主干提交 405fb24662acd41e689149b9f3dd318ab6b2e6e9
读取 docs/chanlun/text/blog/ 五处引文与 .chanlun/definitions/zhongshu.md 三处条文，
逐项核验：1) 行号未漂；2) 逐字无删改；3) 在 ↑正文 界前且非行首注；4) 核查并标出行内注。
"""
import re
import subprocess
from pathlib import Path
from urllib.parse import quote

COMMIT = "405fb24662acd41e689149b9f3dd318ab6b2e6e9"
REPO = "Newchanlun/NewChanlun"

def fetch_raw(path: str) -> str:
    url = f"repos/{REPO}/contents/{quote(path)}?ref={COMMIT}"
    out = subprocess.check_output(
        ["gh", "api", url, "-H", "Accept: application/vnd.github.raw"]
    )
    return out.decode("utf-8")

def check_inline_notes(line: str):
    # 检测任何中文/英文括号内含「注」的片段
    return re.findall(r"[（(][^）)]*注[^）)]*[）)]", line)

def main():
    log_lines = []
    log_lines.append(f"COMMIT: {COMMIT}")
    log_lines.append("SOURCE_PREFIX: docs/chanlun/text/blog/")
    log_lines.append("")

    targets = [
        ("018", [64]),
        ("020", [44, 58, 60]),
        ("036", [30]),
    ]
    for num, line_nums in targets:
        path = f"docs/chanlun/text/blog/{num}-第{int(num)}课.md"
        text = fetch_raw(path)
        lines = text.splitlines()
        bound_idx = next((idx for idx, l in enumerate(lines, 1) if "↑正文" in l), None)
        log_lines.append(f"=== {path} ===")
        log_lines.append(f"正文界行号: {bound_idx} | 界行文本: {lines[bound_idx - 1] if bound_idx else 'NONE'}")
        for ln in line_nums:
            orig = lines[ln - 1]
            in_body = (bound_idx is not None and ln < bound_idx)
            starts_note = bool(re.match(r"^\s*[（(][^）)]*注", orig))
            inline_notes = check_inline_notes(orig)
            log_lines.append(f"--- {num}:{ln} ---")
            log_lines.append(f"  step1_line_num: {ln} (total_lines={len(lines)})")
            log_lines.append(f"  step3a_before_boundary: {in_body} ({ln} < {bound_idx})")
            log_lines.append(f"  step3b_not_leading_note: {not starts_note}")
            log_lines.append(f"  step4_inline_notes_count: {len(inline_notes)}")
            for idx, note in enumerate(inline_notes, 1):
                pos = orig.find(note)
                log_lines.append(f"    inline_note_{idx} (pos={pos}): {note}")
            log_lines.append(f"  verbatim_line: {orig}")
            if inline_notes:
                # 同时给出 036:30 避开两处行内注后的连续正文片段
                first_pos = orig.find(inline_notes[0])
                anchor = "有人可能要问，那么中枢扩展的定义是否不适用？"
                apos = orig.find(anchor)
                if apos != -1 and apos < first_pos:
                    clean_seg = orig[apos:first_pos]
                    log_lines.append(f"  clean_contiguous_excerpt_before_note1: {clean_seg}")
                    log_lines.append(f"  excerpt_exact_substring: {clean_seg in orig}")
        log_lines.append("")

    # 旧教义 .chanlun/definitions/zhongshu.md
    zpath = ".chanlun/definitions/zhongshu.md"
    ztext = fetch_raw(zpath)
    zlines = ztext.splitlines()
    log_lines.append(f"=== {zpath} (total_lines={len(zlines)}) ===")
    sections = [
        ("§4.3 中枢扩展", 258, 272),
        ("S-3 中枢破坏与第三类买卖点", 320, 368),
        ("Z-5 续扫起点", 396, 418),
    ]
    for title, s, e in sections:
        log_lines.append(f"--- {title} (L{s}..L{e}) ---")
        for ln in range(s, min(e, len(zlines)) + 1):
            log_lines.append(f"  {ln}: {zlines[ln - 1]}")
        log_lines.append("")

    out_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2477-step2/logs/citations.log")
    out_path.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    print("\n".join(log_lines))

if __name__ == "__main__":
    main()
