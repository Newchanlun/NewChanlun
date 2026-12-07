from pathlib import Path
import re
source=Path("docs/chanlun/text/blog/108-第108课.md").read_text().splitlines()
text=Path("RhythmFused.lean").read_text().splitlines()
for i,s in enumerate(text,1):
    m=re.fullmatch(r"\[108:(14|36)\] (.*?)(?: -/)?",s)
    if m:
        n=int(m[1])
        assert m[2]==source[n-1], (i,n)
        print(i,n,"逐字一致")
assert sum(s.startswith("[108:") for s in text)==6
print("作者",source[11],"正文界",44,source[43])
