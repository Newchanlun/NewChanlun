import os, re, json, glob

blog_dir = "docs/chanlun/text/blog"
files = sorted(glob.glob(os.path.join(blog_dir, "*.md")))

# Track正文边界
body_bounds = {}
no_marker = []
for f in files:
    bn = os.path.basename(f)
    if bn == "INDEX.md":
        continue
    with open(f, "r", encoding="utf-8") as fh:
        lines = fh.readlines()
    marker_line = None
    for idx, line in enumerate(lines, 1):
        if "↑正文" in line or "正文↑" in line:
            marker_line = idx
            break
    body_bounds[bn] = (marker_line, len(lines))
    if marker_line is None:
        no_marker.append(bn)

print(f"Total lesson files (excl INDEX.md): {len(body_bounds)}")
print(f"Files without ↑正文 marker ({len(no_marker)}): {no_marker}")

# Patterns for Task 1: 小转大
p1 = re.compile(
    r"小转大"
    r"|小级别转大级别"
    r"|小级别.{0,15}转[化变为成]?.{0,6}大级别"
    r"|小级别.{0,15}背[弛驰].{0,20}大级别"
    r"|小级别.{0,15}(引发|导致|演化|演变|积累|拓展|扩展).{0,15}大级别"
    r"|小级别.{0,10}大级别.{0,10}转折"
    r"|低级别.{0,15}(转|引发|导致).{0,10}高级别"
    r"|小背[弛驰].{0,12}大转折"
    r"|背[弛驰].{0,12}转大级别"
    r"|不破位.{0,15}第三类"
    r"|由小.{0,8}转大"
)

# Patterns for Task 2: 极值不在端点 / 标准化 / 结合律重组高低点
p2 = re.compile(
    r"标准化"
    r"|端点"
    r"|(最高|最低|高低点|高点|低点).{0,16}(不在|不是|并非|不一定|不绝对|未必).{0,12}(端点|起点|终点|开始|结束|最高|最低)"
    r"|(起点|终点|开始位置|结束位置|开始点|结束点|分段.{0,6}结束).{0,16}(不是|并非|不一定|不绝对|未必).{0,12}(最高|最低|高低|高点|低点)"
    r"|结合律.{0,30}(高低点|最高|最低|端点|开始|结束|重新组合)"
    r"|重新组合.{0,30}(高低点|最高|最低|端点|开始|结束)"
    r"|(高低点|最高低点).{0,15}(都在|就在|分别在|就是).{0,12}(端点|开始|结束)"
    r"|首尾相连.{0,8}折线"
    r"|没有内部结构.{0,8}基本部件"
    r"|最高.{0,6}最低.{0,10}(不是|不在)"
    r"|高低点.{0,10}不.{0,6}(绝对|一定|必然)"
)

note_head_re = re.compile(r"^\s*[（(【]?(娇注|注|编者注|缠注|整理者注|按)[:：]")
note_inline_re = re.compile(r"[（(](?:娇注|注|编者注|整理者注)[:：][^）)]*[）)]")

def classify_line(bn, lineno, text):
    marker, _ = body_bounds[bn]
    if marker is None:
        sec = "正文(无界标全篇)"
    elif lineno < marker:
        sec = "正文"
    elif lineno == marker:
        sec = "界标行"
    else:
        sec = "答疑"
    head_note = bool(note_head_re.search(text))
    inline_notes = note_inline_re.findall(text)
    return sec, head_note, inline_notes

def lesson_code(bn):
    return bn.split("-")[0]

hits1 = []
hits2 = []
cooccur = []

for f in files:
    bn = os.path.basename(f)
    if bn == "INDEX.md":
        continue
    code = lesson_code(bn)
    with open(f, "r", encoding="utf-8") as fh:
        lines = [l.rstrip("\r\n") for l in fh.readlines()]
    h1_lines = []
    h2_lines = []
    for idx, text in enumerate(lines, 1):
        sec, hn, inl = classify_line(bn, idx, text)
        m1 = p1.search(text)
        m2 = p2.search(text)
        if m1:
            rec = {"file": bn, "cite": f"{code}:{idx}", "line": idx, "sec": sec, "head_note": hn, "inline_notes": inl, "match": m1.group(0), "text": text}
            hits1.append(rec)
            h1_lines.append((idx, sec, text))
        if m2:
            rec = {"file": bn, "cite": f"{code}:{idx}", "line": idx, "sec": sec, "head_note": hn, "inline_notes": inl, "match": m2.group(0), "text": text}
            hits2.append(rec)
            h2_lines.append((idx, sec, text))
    # Check co-occurrence within ±20 lines in same lesson
    for l1, s1, t1 in h1_lines:
        for l2, s2, t2 in h2_lines:
            if abs(l1 - l2) <= 20:
                cooccur.append({
                    "file": bn,
                    "cite1": f"{code}:{l1}", "sec1": s1, "text1": t1[:120],
                    "cite2": f"{code}:{l2}", "sec2": s2, "text2": t2[:120],
                    "dist": l2 - l1
                })

out = {
    "no_marker": no_marker,
    "hits1_count": len(hits1),
    "hits2_count": len(hits2),
    "cooccur_count": len(cooccur),
    "hits1": hits1,
    "hits2": hits2,
    "cooccur": cooccur,
}
with open("/Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/search_raw.json", "w", encoding="utf-8") as fh:
    json.dump(out, fh, ensure_ascii=False, indent=2)

print(f"Hits1 (小转大): {len(hits1)} (正文: {sum(1 for h in hits1 if h['sec'].startswith('正文'))}, 答疑: {sum(1 for h in hits1 if h['sec']=='答疑')})")
print(f"Hits2 (极值/端点/标准化): {len(hits2)} (正文: {sum(1 for h in hits2 if h['sec'].startswith('正文'))}, 答疑: {sum(1 for h in hits2 if h['sec']=='答疑')})")
print(f"Co-occurrences within ±20 lines: {len(cooccur)}")
