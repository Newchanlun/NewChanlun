import os, glob

cites_1 = [
    # 正文作者
    "030:28", "041:22", "043:24", "043:26", "043:32", "043:34", "043:38",
    "043:40", "043:42", "043:44", "043:48",
    "044:14", "044:16", "044:18", "044:20", "044:22", "044:24", "044:26",
    "044:30", "044:32", "044:36", "044:38", "044:44", "044:48", "044:50",
    "047:26", "049:54", "053:28", "056:50", "056:64", "056:66",
    "060:44", "064:28", "064:34", "072:72", "077:80",
    # 正文区编者注/娇注
    "039:34", "043:14", "044:28", "044:40", "044:42", "044:46", "044:52",
    "044:54", "044:56", "044:58", "044:60", "069:38", "098:18",
    # 答疑/解盘作者
    "028:1078", "029:256", "031:203", "031:276", "031:309",
    "041:239", "042:376", "043:194", "043:321", "047:179",
    "048:80", "048:84", "048:164", "050:146", "050:152",
    "052:222", "054:132", "066:198", "103:180", "105:452", "106:186",
    # 答疑区非作者/注
    "029:408", "043:198", "044:211", "053:38", "053:40", "053:42",
]

cites_2 = [
    # 正文作者
    "018:58", "021:66", "036:20", "053:18", "053:20", "054:22", "054:54",
    "056:54", "057:26", "057:28", "070:48", "078:20", "078:42", "078:58", "078:60",
    # 答疑作者
    "024:158", "025:322", "043:258", "043:260",
    "052:320", "052:324", "052:328", "052:330",
    "064:468", "066:68", "070:128", "070:148", "078:259", "081:504", "081:508",
    # 答疑区非作者
    "067:140",
]

file_map = {}
for f in glob.glob("docs/chanlun/text/blog/*.md"):
    bn = os.path.basename(f)
    if bn == "INDEX.md": continue
    code = bn.split("-")[0]
    with open(f, encoding="utf-8") as fh:
        lines = [l.rstrip("\r\n") for l in fh.readlines()]
    marker = next((i for i, l in enumerate(lines, 1) if "↑正文" in l or "正文↑" in l), None)
    file_map[code] = (bn, marker, lines)

def dump(cites, title, fh):
    fh.write(f"=== {title} ===\n")
    for c in cites:
        code, ln = c.split(":")
        ln = int(ln)
        bn, marker, lines = file_map[code]
        sec = "正文(无界标)" if marker is None else ("正文" if ln < marker else ("界标" if ln == marker else "答疑"))
        txt = lines[ln - 1]
        fh.write(f"[{c}] ({bn}, marker={marker}, {sec})\n{txt}\n\n")

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/verified_quotes.txt", "w", encoding="utf-8") as out:
    dump(cites_1, "SECTION 1: 小转大", out)
    dump(cites_2, "SECTION 2: 极值不在端点/标准化", out)

print("Verified quotes extracted successfully. Total cites1:", len(cites_1), "cites2:", len(cites_2))
