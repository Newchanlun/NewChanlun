#!/usr/bin/env python3
import json, re, os

OUT_DIR = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check"
DRAFTS_DIR = os.path.join(OUT_DIR, "drafts")
GH_DIR = os.path.join(OUT_DIR, "gh")

pr2635 = json.load(open(os.path.join(GH_DIR, "pr-2635.json")))
pr2643 = json.load(open(os.path.join(GH_DIR, "pr-2643.json")))

comment_map = {}
for pr in (pr2635, pr2643):
    for c in pr["comments"]:
        comment_map[c["url"]] = c["body"]

for df in ["closeout-2622.md", "closeout-2623.md", "closeout-2624.md", "closeout-2625.md"]:
    text = open(os.path.join(DRAFTS_DIR, df)).read()
    print(f"=== {df} ===")
    # 1. Check all blockquotes following comment URLs
    lines = text.splitlines()
    for i, line in enumerate(lines):
        m = re.search(r"(https://github\.com/Newchanlun/NewChanlun/pull/\d+#issuecomment-\d+)", line)
        if m and i + 1 < len(lines) and lines[i+1].strip().startswith("> "):
            url = m.group(1)
            quote = lines[i+1].strip()[2:]
            orig_first = comment_map[url].splitlines()[0]
            if quote != orig_first:
                print(f"  QUOTE MISMATCH line {i+2} for {url}:")
                print(f"    draft: {quote!r}")
                print(f"    orig : {orig_first!r}")
            else:
                print(f"  quote OK: {url.split('#')[-1]}")
    # 2. Check lesson citations \d{3}:\d+
    cites = re.findall(r"\b\d{3}:\d+\b", text)
    print(f"  lesson refs: {cites}")
    # 3. Check evaluative words / em-dash
    for kw in ["完整", "全部解决", "充分", "彻底", "完美", "完全", "——", "—"]:
        hits = [ (idx+1, l) for idx, l in enumerate(lines) if kw in l ]
        if hits:
            print(f"  keyword {kw!r} hits: {[(ln, s[:80]) for ln, s in hits]}")
    # 4. Check all github links in draft
    urls = sorted(set(re.findall(r"https://github\.com/[^\s)\]]+", text)))
    print(f"  URLs ({len(urls)}): {urls}")
