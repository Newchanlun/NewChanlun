from pathlib import Path
i=Path("comment-intro.md").read_text().rstrip()
ed=Path("edits.md").read_text()
opt,main=ed.split("**[CutChainBasics.lean:8",1)
txt=i+"\n\n**[CutChainBasics.lean:8"+main.rstrip()+"\n\n### 观察，不计阻断\n\n区间模块总述可以作合读，也可能让读者误以为有单独的多区间缺口命题。可用下面一句区分两者。\n\n"+opt.rstrip()+"\n"
Path("COMMENT.md").write_text(txt)

