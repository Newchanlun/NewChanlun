"""生成供 W5 复核的消费副本；永远不改输入 Kernel。"""
from pathlib import Path
import sys

src, out = map(Path, sys.argv[1:])
text = src.read_bytes()
start = '/-! # 统计口径定义'.encode()
end = '/-! # 内核判例'.encode()
imp = b'public import Chan.Audit.Cases.Fm85AuthorCases'
target = b'public import Chan.Audit.Separation.Fm60bLegacyTally'
if any(text.count(key) != 1 for key in (start, end, imp)) or target in text:
    raise SystemExit('输入不是有且只有一个内嵌定义区的原 Kernel。')
i, j = text.index(start), text.index(end)
if not (text.index(imp) < i < j):
    raise SystemExit('原 Kernel 区段顺序不匹配。')
with out.open('xb') as f:
    f.write(text[:i].replace(imp, imp + b'\n' + target) + text[j:])
