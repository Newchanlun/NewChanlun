from pathlib import Path
import re,sys
p=Path("source")
p.mkdir(exist_ok=True)
for section in Path("review.diff").read_text().split("diff --git ")[1:]:
    lines=section.splitlines()
    name=lines[0].split()[-1].split("/")[-1]
    src="\n".join(x[1:] for x in lines if x.startswith("+") and not x.startswith("+++"))+"\n"
    (p/name).write_text(src)
    print(name, len(src.splitlines()))
    rows=src.splitlines()
    for match in re.finditer(r"/-(?:!|-).*?-/",src,flags=re.S):
        end=src.count("\n",0,match.end())
        start=src.count("\n",0,match.start())+1
        print(f"{start}: {match[0]}")
        for i in range(end+1,min(end+10,len(rows))):
            if re.match(r"(private |@\[expose\] )?(abbrev|theorem|def) ",rows[i]):
                for j in range(i,min(i+16,len(rows))):
                    print(rows[j])
                    if ":= " in rows[j] or rows[j].endswith(":="): break
                break
            if rows[i].startswith("/-"): break
