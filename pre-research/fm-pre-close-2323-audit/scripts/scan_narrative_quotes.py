#!/usr/bin/env python3
"""Independent scanner for quoted snippets in narrative lines with lesson:line refs."""
import json
import re
from pathlib import Path
import yaml

REPO = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/build/repo")
BLOG_DIR = REPO / "docs/chanlun/text/blog"


def load_blog():
    lessons = {}
    for p in sorted(BLOG_DIR.glob("*.md")):
        m = re.match(r"^(\d{3})-", p.name)
        if not m:
            continue
        lessons[m.group(1)] = p.read_text(encoding="utf-8").splitlines()
    return lessons


def parse_refs(text):
    """Extract all lesson:line references, including comma-separated and range forms like 071:18,40,42 or 093:26–30."""
    refs = []
    # Match NNN:L1,L2-L3 etc.
    for m in re.finditer(r"(\d{3}):(\d+(?:[–\-]\d+)?(?:,\s*\d+(?:[–\-]\d+)?)*)", text):
        lesson = m.group(1)
        rest = m.group(2)
        for part in re.split(r",\s*", rest):
            rm = re.fullmatch(r"(\d+)[–\-](\d+)", part)
            if rm:
                a, b = int(rm.group(1)), int(rm.group(2))
                for x in range(a, b + 1):
                    refs.append((lesson, x))
            else:
                refs.append((lesson, int(part)))
    return refs


def find_quotes_in_line(line):
    """Find all quoted spans using “...”, 「...」, 『...』."""
    res = []
    for pat, qtype in [(r"“([^”]+)”", "curly"), (r"「([^」]+)」", "corner"), (r"『([^』]+)』", "double_corner")]:
        for m in re.finditer(pat, line):
            res.append((m.start(), m.end(), qtype, m.group(1)))
    res.sort()
    return res


def scan_file(rel_path, lessons, skip_yaml_quote=False, strip_designated_lean=False):
    path = REPO / rel_path
    lines = path.read_text(encoding="utf-8").splitlines()
    hits = []
    for lno, raw_line in enumerate(lines, 1):
        line = raw_line
        if skip_yaml_quote and re.match(r"^\s*quote:\s*", line):
            continue
        if strip_designated_lean:
            # Remove designated [NNN:L]「...」 so we only inspect narrative text
            line = re.sub(r"\[\d{3}:\d+\]「[^」]*」", "", line)
        refs = parse_refs(line)
        if not refs:
            continue
        quotes = find_quotes_in_line(line)
        if not quotes:
            continue
        # Fetch blog texts for all refs on this line
        ref_texts = {}
        for les, ln in refs:
            key = f"{les}:{ln}"
            if les in lessons and 1 <= ln <= len(lessons[les]):
                ref_texts[key] = lessons[les][ln - 1]
            else:
                ref_texts[key] = None
        for start, end, qtype, qtext in quotes:
            matched_in = [k for k, v in ref_texts.items() if v is not None and qtext in v]
            if not matched_in:
                hits.append({
                    "file": rel_path,
                    "line": lno,
                    "qtype": qtype,
                    "quote": qtext,
                    "refs": list(ref_texts.keys()),
                    "full_line": raw_line.strip(),
                    "ref_texts": ref_texts,
                })
    return hits


def main():
    lessons = load_blog()
    targets = [
        ("formal_math/formalization.yaml", True, False),
        ("formal_math/HISTORY.md", False, False),
        ("formal_math/Chan/Audit/Literal/DynamicsAndAudit.lean", False, True),
        ("formal_math/Chan/Audit/Literal/OrderAndCenter.lean", False, True),
        ("formal_math/Chan/Audit/Literal/PenAndSegment.lean", False, True),
        ("formal_math/Chan/Audit/Literal/SignalsAndLevels.lean", False, True),
    ]
    all_hits = []
    for rel, syq, sdl in targets:
        hits = scan_file(rel, lessons, skip_yaml_quote=syq, strip_designated_lean=sdl)
        print(f"{rel}: {len(hits)} non-verbatim quoted spans on ref lines")
        all_hits.extend(hits)

    print(f"\nTOTAL non-verbatim quoted spans on lines with lesson:line refs: {len(all_hits)}\n")
    for idx, h in enumerate(all_hits, 1):
        fname = Path(h["file"]).name
        print(f"[{idx:03d}] {fname}:{h['line']} | refs={','.join(h['refs'])} | 「{h['quote']}」")
        print(f"      ctx: {h['full_line'][:180]}")

    out = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/logs/narrative_scan.json")
    out.write_text(json.dumps(all_hits, ensure_ascii=False, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
