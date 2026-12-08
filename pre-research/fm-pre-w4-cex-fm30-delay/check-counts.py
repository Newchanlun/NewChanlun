"""核对穷举覆盖数，摘取归属与封口读数结果。"""
from pathlib import Path
import re

data = Path(__file__).with_name("enumeration.log").read_text()
assert "error:" not in data and "warning:" not in data
parts = re.split(r"^价格域 (\d+)，初始方向 (上|下)，按长度的历史数 #\[([^\]]*)\]\s*$", data, flags=re.M)
assert len(parts) == 1 + 4 * 10
seen = set()
for q, d, counts, chunk in zip(parts[1::4], parts[2::4], parts[3::4], parts[4::4]):
    q = int(q)
    assert (q, d) not in seen
    seen.add((q, d))
    counts = [int(a) for a in counts.split(",")]
    m = q * (q + 1) // 2
    assert counts == [m**n for n in range(7)]
    print(f"Fin {q}，{d}：历史 {sum(counts):,}，归属比较 {sum(i * c for i, c in enumerate(counts)):,}")
    byk = re.findall(r"延迟 (\d+)：\{([^}]+)\}", chunk)
    assert len(byk) == 6
    for k, row in byk:
        k = int(k)
        t = {name: int(n) for name, n in re.findall(r"(\w+) := (\d+)", row)}
        assert t["checks"] == sum((i - k) * c for i, c in enumerate(counts) if i > k)
        assert t["ownerDiff"] == t["sealedRewrite"] == 0
        if k == 5:
            assert all(t[field] == 0 for field in ("rangeDiff", "spanDiff", "countDiff", "sealedDiff"))
        if q == 1:
            assert t["rangeDiff"] == t["countDiff"] == t["sealedDiff"] == 0
            if k < 5:
                assert t["spanRewrite"] > 0
        if q >= 2 and k < 5:
            assert all(t[field] > 0 for field in ("rangeRewrite", "spanRewrite", "countDiff", "sealedDiff"))
        print(f"  k={k}：封口位置变化 {t['sealedDiff']:,}；两边已封口 {t['sealedPresent']:,}；已封口改写 {t['sealedRewrite']:,}")
    a, b, c = map(int, re.search(
        r"差异）：\((\d+), \((\d+), (\d+)\)\)", chunk).groups())
    assert a == b and c == 0
    assert a > 0 if q >= 2 else a == 0
    print(f"  以来源末端计：检查 {a:,}，零延迟差异 {b:,}，一步延迟差异 {c:,}")
