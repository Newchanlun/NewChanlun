import os, re, json, glob

blog_dir = "docs/chanlun/text/blog"
files = sorted(glob.glob(os.path.join(blog_dir, "*.md")))

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/search_raw.json") as fh:
    prev = json.load(fh)
prev1 = set(h["cite"] for h in prev["hits1"])
prev2 = set(h["cite"] for h in prev["hits2"])

# Round 2 wider patterns for Task 1 (小转大)
p1_wide = re.compile(
    r"(小级别.{0,40}大级别|大级别.{0,40}小级别)"
    r"|背[弛驰]级别小于"
    r"|转大级别"
    r"|小转大"
    r"|第二中枢.{0,20}第三类"
    r"|最后一个次级别中枢.{0,20}第三类"
    r"|不破位.{0,20}(买点|卖点|反转|转折)"
)

# Round 2 wider patterns for Task 2 (极值不在端点 / 规范化 / 标准化 / 结合律使高低点在端)
p2_wide = re.compile(
    r"规范化"
    r"|波动区域"
    r"|(最高|最低|高低点).{0,25}(结束|开始|起点|终点|端点|位置)"
    r"|(结束|开始|起点|终点|端点|位置).{0,25}(最高|最低|高低点)"
    r"|结合律.{0,40}(高低|最高|最低|端点|线段)"
    r"|(当成|看成).{0,10}(一个|没有内部结构的)?线段"
    r"|没有内部结构"
    r"|不是.{0,6}(最高|最低)"
    r"|不一定.{0,10}(最高|最低|高低)"
    r"|不绝对.{0,10}(最高|最低|高低|开始|结束)"
)

body_bounds = {}
for f in files:
    bn = os.path.basename(f)
    if bn == "INDEX.md": continue
    with open(f, "r", encoding="utf-8") as fh:
        lines = fh.readlines()
    m = None
    for idx, line in enumerate(lines, 1):
        if "↑正文" in line or "正文↑" in line:
            m = idx; break
    body_bounds[bn] = m

extra1 = []
extra2 = []

for f in files:
    bn = os.path.basename(f)
    if bn == "INDEX.md": continue
    code = bn.split("-")[0]
    m = body_bounds[bn]
    with open(f, "r", encoding="utf-8") as fh:
        lines = [l.rstrip("\r\n") for l in fh.readlines()]
    for idx, text in enumerate(lines, 1):
        sec = "正文(无界标)" if m is None else ("正文" if idx < m else ("界标" if idx == m else "答疑"))
        cite = f"{code}:{idx}"
        if cite not in prev1:
            mt = p1_wide.search(text)
            if mt:
                extra1.append((cite, sec, mt.group(0), text))
        if cite not in prev2:
            mt = p2_wide.search(text)
            if mt:
                extra2.append((cite, sec, mt.group(0), text))

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/round2_extra.txt", "w", encoding="utf-8") as out:
    out.write(f"=== EXTRA 1 (count={len(extra1)}) ===\n")
    for c, s, mt, t in extra1:
        ex = t if len(t) <= 350 else f"(len={len(t)}) ...{t[max(0,t.find(mt)-100):t.find(mt)+len(mt)+180]}..."
        out.write(f"{c} ({s}) | match={mt} | {ex}\n")
    out.write(f"\n=== EXTRA 2 (count={len(extra2)}) ===\n")
    for c, s, mt, t in extra2:
        ex = t if len(t) <= 350 else f"(len={len(t)}) ...{t[max(0,t.find(mt)-100):t.find(mt)+len(mt)+180]}..."
        out.write(f"{c} ({s}) | match={mt} | {ex}\n")

print(f"Extra1: {len(extra1)}, Extra2: {len(extra2)}")
