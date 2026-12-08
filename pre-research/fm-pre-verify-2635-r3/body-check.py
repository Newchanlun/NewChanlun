"""从两轮评论和两份正文取可复查的逐句证据。"""
import difflib
import json
from pathlib import Path

p = Path(__file__).resolve().parent
r2 = json.loads((p / "r2.json").read_text())
r1 = json.loads((p / "r1.json").read_text())
prev = (p / "previous-body.log").read_text().splitlines()
body = (p / "body.md").read_text().splitlines()

for e in [r1, r2]:
    print(e["html_url"], e["created_at"])
old = [s.removeprefix("原句：") for s in r2["body"].splitlines() if s.startswith("原句：")]
new = [s.removeprefix("替换：") for s in r2["body"].splitlines() if s.startswith("替换：")]
assert len(old) == len(new) == 3
for i, o, n in zip([65, 100, 108], old, new):
    assert o in prev[i-1] and n in body[i-1]
    assert prev[i-1].replace(o, n) == body[i-1]
    print(f"正文第 {i} 行，精确替换：{n}")
print("两版正文行差（从 1 起，左闭右开）：")
for tag, a, b, c, d in difflib.SequenceMatcher(a=prev, b=body, autojunk=False).get_opcodes():
    if tag != "equal":
        print(tag, (a+1,b+1), (c+1,d+1))
print("旧第104行：", prev[103])
print("新第104行：", body[103])
print("新第112行：", body[111])
print("第一轮同题检查：", next(s for s in r1["body"].splitlines() if s.startswith("**第 7 项")))
print("第二轮阻断：", r2["body"].splitlines()[0])
print("第二轮观察：", next(s for s in r2["body"].splitlines() if s.startswith("**观察。**")))

