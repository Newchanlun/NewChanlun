from pathlib import Path
import json

old = Path("body-r4.md").read_bytes()
new = Path("body.md").read_bytes()
history = json.loads(Path("edits.json").read_bytes())
versions = history["data"]["repository"]["pullRequest"]["userContentEdits"]["nodes"]
latest, previous = versions
for edit, body in ((previous, old), (latest, new)):
    assert edit["deletedAt"] is None
    assert edit["diff"].encode() + b"\n" == body
    print(f'{edit["editedAt"]}: edit history equals saved gh body (including gh final LF)')

ref = Path("round4.md").read_bytes().splitlines()
def quoted(prefix):
    match, = [line for line in ref if line.startswith(prefix)]
    return match.removeprefix(prefix)

before = quoted("原句：".encode())
after = quoted("替换：".encode())
assert old.count(before) == new.count(after) == 1
assert old.count(after) == new.count(before) == 0
assert old.replace(before, after, 1) == new
start = old.index(before)
line = old[:start].count(b"\n") + 1
assert new[:start] == old[:start]
assert new[start + len(after):] == old[start + len(before):]
print(f'line={line}, identical prefix={start}, identical suffix={len(old)-start-len(before)} bytes')
print(f'{len(old)} -> {len(new)} bytes; only replacement: {len(before)} -> {len(after)} bytes')
print(after.decode())
