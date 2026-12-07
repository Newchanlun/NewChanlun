import json
import re
from pathlib import Path

here = Path(__file__).resolve().parent


def read_json(name):
    return json.loads((here / name).read_bytes())


previous = read_json("r2-before-post.json")
current = read_json("current.json")
record = read_json("r2-comment.json")["body"]
old = re.search(r"^原句：([^\r\n]+)", record, re.M).group(1)
new = re.search(r"^替换：([^\r\n]+)", record, re.M).group(1)
body = previous["body"]
assert body.count(old) == 1 and body.count(new) == 0
assert body.replace(old, new, 1).encode() == current["body"].encode()
assert (here / "pr-body-r3.md").read_bytes() == current["body"].encode() + b"\n"
line = body[:body.index(old)].count("\n") + 1
assert previous["headRefOid"] == current["headRefOid"]
for label, value in (
    ("head_sha", current["headRefOid"]),
    ("base_sha", current["baseRefOid"]),
    ("base_branch", current["baseRefName"]),
    ("重算的稳定 patch-id", (here / "patch-id.txt").read_text().split()[0]),
):
    assert f"| {label} | `{value}` |" in record
    print(f"{label}：{value}")
print(f"第 {line} 行，按第二轮实贴评论替换一句后，两份正文的 UTF-8 字节完全相同。")
print(f"原句：{old}")
print(f"替换：{new}")
