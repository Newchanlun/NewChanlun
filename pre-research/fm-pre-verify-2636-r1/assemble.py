from pathlib import Path
import re,collections
root=Path(__file__).parent
def read(n):return (root/n).read_text()
matrix=read("逐条核验.md")
names=[l.split("|")[2].strip() for l in matrix.splitlines() if l.startswith("|") and "| 是" in l]
axioms=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",read("axioms.log"))
assert len(names)==len(set(names))==len(axioms)==50
assert set(names)=={name.rsplit(".",1)[1] for name,_ in axioms}
counts=collections.Counter(tuple(v.strip() for v in group.split(",")) for _,group in axioms)
assert counts=={("propext",):6,("propext","Quot.sound"):35,("propext","Classical.choice","Quot.sound"):9}
body=read("结论.md")+"\n```text\n"+read("gate.log")+"```\n\n"+read("更正清单.md")+"\n"+matrix+"\n"+read("其他核对.md")
assert "—" not in body and "🤖" not in body
assert len(body.encode())<65536
(root/"COMMENT.md").write_text(body)
print("50 条与内核日志逐名对应；评论字节数",len(body.encode()))

