#!/usr/bin/env python3
"""Independent verification of all designated citations in formalization.yaml and Chan/Audit/Literal/*.lean."""
import json
import re
import sys
from pathlib import Path
import yaml

REPO = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/build/repo")
BLOG_DIR = REPO / "docs/chanlun/text/blog"
YAML_PATH = REPO / "formal_math/formalization.yaml"
LITERAL_DIR = REPO / "formal_math/Chan/Audit/Literal"


def load_blog():
    lessons = {}
    for p in sorted(BLOG_DIR.glob("*.md")):
        m = re.match(r"^(\d{3})-", p.name)
        if not m:
            continue
        code = m.group(1)
        lines = p.read_text(encoding="utf-8").splitlines()
        body_end = None
        for idx, line in enumerate(lines, 1):
            if "↑正文" in line:
                body_end = idx
                break
        lessons[code] = {
            "path": p,
            "lines": lines,
            "body_end": body_end,
        }
    return lessons


def check_quote(lessons, cite, quote):
    m = re.fullmatch(r"(\d{3}):(\d+)", cite)
    if not m:
        return {"ok": False, "reason": f"bad cite format: {cite}"}
    code, lno = m.group(1), int(m.group(2))
    if code not in lessons:
        return {"ok": False, "reason": f"lesson {code} missing"}
    info = lessons[code]
    if lno < 1 or lno > len(info["lines"]):
        return {"ok": False, "reason": f"line {lno} out of range 1..{len(info['lines'])}"}
    raw_line = info["lines"][lno - 1]
    in_line = quote in raw_line
    pos = raw_line.find(quote) if in_line else -1
    in_body = (info["body_end"] is None) or (lno < info["body_end"])
    line_start_note = bool(re.match(r"^\s*[（(](?:注|娇注|娇)[：:]", raw_line))
    inline_note_in_quote = bool(re.search(r"[（(](?:注|娇注|娇)[：:]", quote))
    return {
        "ok": in_line,
        "pos": pos,
        "in_body": in_body,
        "body_end": info["body_end"],
        "line_start_note": line_start_note,
        "inline_note_in_quote": inline_note_in_quote,
        "raw_line": raw_line,
        "lesson_file": info["path"].name,
    }


def extract_yaml_quotes():
    text = YAML_PATH.read_text(encoding="utf-8")
    entries = yaml.safe_load(text)
    # Also find approximate line numbers by scanning text
    raw_lines = text.splitlines()
    results = []
    # Map (entry_id, cite_idx) to line number of cite & quote
    entry_starts = {}
    for idx, line in enumerate(raw_lines, 1):
        m = re.match(r"^- id:\s*(\S+)", line)
        if m:
            entry_starts[m.group(1)] = idx

    for e in entries:
        eid = e["id"]
        start_ln = entry_starts.get(eid, 1)
        # Find citations block for this entry
        cites = e.get("citations") or []
        search_from = start_ln - 1
        for ci, c in enumerate(cites):
            cite_str = c["cite"]
            quote_str = c["quote"]
            cite_ln = None
            quote_ln = None
            for idx in range(search_from, len(raw_lines)):
                if f'cite: "{cite_str}"' in raw_lines[idx] or f"cite: '{cite_str}'" in raw_lines[idx] or raw_lines[idx].strip() == f"- cite: {cite_str}":
                    cite_ln = idx + 1
                    for j in range(idx + 1, min(idx + 12, len(raw_lines))):
                        if raw_lines[j].strip().startswith("quote:"):
                            quote_ln = j + 1
                            search_from = j + 1
                            break
                    break
            results.append({
                "source": "yaml",
                "entry_id": eid,
                "file": "formal_math/formalization.yaml",
                "cite_line": cite_ln,
                "quote_line": quote_ln,
                "cite": cite_str,
                "tier": c.get("tier"),
                "source_tag": c.get("source_tag"),
                "admit_id": c.get("admit_id"),
                "quote": quote_str,
            })
    return results


def extract_lean_quotes():
    results = []
    other_docstring_refs = []
    for p in sorted(LITERAL_DIR.glob("*.lean")):
        text = p.read_text(encoding="utf-8")
        # Find every docstring /-- ... -/
        for dm in re.finditer(r"/--(.*?)-/", text, re.S):
            doc_body = dm.group(1)
            doc_start_offset = dm.start()
            # Scan lines inside docstring
            doc_start_line = text.count("\n", 0, doc_start_offset) + 1
            # Find all [NNN:L]「...」 (note: quote may not span newlines or could span? Check both)
            for qm in re.finditer(r"\[(\d{3}:\d+)\]「([^」]*)」", doc_body):
                cite_str = qm.group(1)
                quote_str = qm.group(2)
                abs_offset = dm.start(1) + qm.start()
                ln = text.count("\n", 0, abs_offset) + 1
                # Determine line prefix to see if 引文 / 旁证
                line_start = text.rfind("\n", 0, abs_offset) + 1
                line_end = text.find("\n", abs_offset)
                if line_end == -1:
                    line_end = len(text)
                full_line = text[line_start:line_end]
                is_tier2 = ("旁证" in full_line) or ("二级" in full_line)
                results.append({
                    "source": "lean",
                    "file": f"formal_math/Chan/Audit/Literal/{p.name}",
                    "cite_line": ln,
                    "quote_line": ln,
                    "cite": cite_str,
                    "tier": 2 if is_tier2 else 1,
                    "line_prefix": full_line[:30].strip(),
                    "quote": quote_str,
                })
            # Check if there are any other 「...」 with ddd:ddd in doc_body not matched above
            stripped = re.sub(r"\[\d{3}:\d+\]「[^」]*」", "", doc_body)
            if re.search(r"\d{3}:\d+", stripped) and re.search(r"[「“\"『]", stripped):
                for rel_idx, dline in enumerate(stripped.splitlines()):
                    if re.search(r"\d{3}:\d+", dline) and re.search(r"[「“\"『]", dline):
                        other_docstring_refs.append({
                            "file": p.name,
                            "line": doc_start_line + rel_idx,
                            "text": dline.strip(),
                        })
    return results, other_docstring_refs


def main():
    lessons = load_blog()
    print(f"Loaded {len(lessons)} blog lessons")

    yaml_items = extract_yaml_quotes()
    lean_items, other_refs = extract_lean_quotes()
    all_items = yaml_items + lean_items

    stats = {
        "yaml_total": len(yaml_items),
        "yaml_t1": sum(1 for x in yaml_items if x["tier"] == 1),
        "yaml_t2": sum(1 for x in yaml_items if x["tier"] == 2),
        "lean_total": len(lean_items),
        "lean_t1": sum(1 for x in lean_items if x["tier"] == 1),
        "lean_t2": sum(1 for x in lean_items if x["tier"] == 2),
        "grand_total": len(all_items),
    }
    print("Counts:", json.dumps(stats, ensure_ascii=False))

    failures = []
    tier_anomalies = []
    inline_notes = []
    line_start_notes = []

    for item in all_items:
        res = check_quote(lessons, item["cite"], item["quote"])
        item["check"] = res
        if not res["ok"]:
            failures.append(item)
        if item["tier"] == 1 and not res.get("in_body", True):
            tier_anomalies.append(("t1_after_body_end", item))
        if item["tier"] == 1 and res.get("line_start_note"):
            tier_anomalies.append(("t1_line_start_note", item))
        if res.get("inline_note_in_quote"):
            inline_notes.append(item)
        if res.get("line_start_note"):
            line_start_notes.append(item)

    print(f"Non-contiguous failures: {len(failures)}")
    for f in failures:
        print(f"  FAIL: {f['file']}:{f['quote_line']} [{f['cite']}] tier={f['tier']} entry={f.get('entry_id')}")
        print(f"    quote: {f['quote']}")
        print(f"    raw  : {f['check']['raw_line']}")

    print(f"Tier1 body/note anomalies: {len(tier_anomalies)}")
    for kind, x in tier_anomalies:
        print(f"  ANOM {kind}: {x['file']}:{x['quote_line']} [{x['cite']}] body_end={x['check']['body_end']}")

    print(f"Inline note inside quote: {len(inline_notes)}")
    for x in inline_notes:
        print(f"  INLINE_NOTE: {x['file']}:{x['quote_line']} [{x['cite']}] tier={x['tier']} quote={x['quote'][:80]}")

    print(f"Line-start note lines referenced: {len(line_start_notes)}")
    for x in line_start_notes:
        print(f"  LINE_START_NOTE: {x['file']}:{x['quote_line']} [{x['cite']}] tier={x['tier']}")

    print(f"Other docstring lines with ddd:ddd and quotes (outside [NNN:L]「...」): {len(other_refs)}")
    for r in other_refs:
        print(f"  OTHER_DOC: {r['file']}:{r['line']}: {r['text']}")

    out_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/logs/designated_quotes.json")
    out_path.write_text(json.dumps({
        "stats": stats,
        "failures": failures,
        "other_docstring_refs": other_refs,
    }, ensure_ascii=False, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
