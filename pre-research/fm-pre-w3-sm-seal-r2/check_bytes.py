from pathlib import Path

old = Path("RhythmFused.lean").read_bytes()
new = Path("RhythmFused2.lean").read_bytes()
rep = Path("FIRST.md").read_bytes()
a, b = old.splitlines(keepends=True), new.splitlines(keepends=True)
assert len(a) == len(b) == 86
assert [i for i, (x, y) in enumerate(zip(a, b), 1) if x != y] == [56]
start, end = (s.encode() for s in ("将第 56 行整句替为：「", "」只建议改文档串"))
assert rep.count(start) == rep.count(end) == 1
prescribed = rep.split(start)[1].split(end)[0]
assert a[55].endswith(b"\n") and not a[55].endswith(b"\r\n")
assert b[55] == prescribed + b"\n"
assert old == b"".join(a[:55]) + a[55] + b"".join(a[56:])
assert new == b"".join(a[:55]) + prescribed + b"\n" + b"".join(a[56:])
print(f"两版各 {len(a)} 行；仅第 56 行改变，行尾均为 LF。")
print(f"首轮替换正文 {len(prescribed)} 字节；与第二版第 56 行逐字节相同。")
print(f"该行之前 {sum(map(len, a[:55]))} 字节、之后 {sum(map(len, a[56:]))} 字节未变。")
