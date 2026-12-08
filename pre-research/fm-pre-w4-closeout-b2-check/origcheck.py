import re, sys
rep = open(sys.argv[1], encoding="utf-8").read()
drafts = {k: open(f"drafts/draft-{k}.md", encoding="utf-8").read() for k in ("2649", "2650", "2651")}
sections = re.split(r"^## draft-(\d{4})\.md", rep, flags=re.M)
# sections: [pre, num, body, num, body, ...]
for i in range(1, len(sections), 2):
    num, body = sections[i], sections[i + 1]
    body = body.split("\n## D 项")[0]
    blocks = re.findall(r"原句[^\n]*：\n\n```\n(.*?)\n```", body, flags=re.S)
    for b in blocks:
        cnt = drafts[num].count(b)
        print(num, "count=%d" % cnt, b[:40].replace("\n", " "))
