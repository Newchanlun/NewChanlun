#!/usr/bin/env python3
"""镜像基线定义，在有限价格格上枚举；内核见证另由 Lean 核验。"""
from collections import Counter
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Merged:
    lo: int
    hi: int
    first: int
    last: int
    low_at: int
    high_at: int

    @property
    def price(self):
        return self.lo, self.hi


def contains(a, b):
    return a[0] <= b[0] and b[1] <= a[1]


def incl(a, b):
    return contains(a, b) or contains(b, a)


def up(a, b):
    return a[0] < b[0] and a[1] < b[1]


def down(a, b):
    return up(b, a)


def classify(a, b, c):
    if up(a, b):
        return "升" if up(b, c) else "顶" if down(b, c) else None
    if down(a, b):
        return "降" if down(b, c) else "底" if up(b, c) else None
    return None


def shapes(a, b, c):
    return [label for label, holds in (
        ("升", up(a, b) and up(b, c)), ("降", down(a, b) and down(b, c)),
        ("顶", up(a, b) and down(b, c)), ("底", down(a, b) and up(b, c)),
    ) if holds]


def indexed(prices, noisy=False):
    if noisy:
        return tuple(Merged(l, h, 17-i, 31+i, 0, 99) for i, (l, h) in enumerate(prices))
    return tuple(Merged(l, h, i, i, i, i) for i, (l, h) in enumerate(prices))


def normalize(prices, direction):
    out = []
    for b in indexed(prices):
        if not out:
            out.append(b)
            continue
        a = out[-1]
        if incl(a.price, b.price):
            lo = b.lo > a.lo if direction else b.lo < a.lo
            hi = b.hi > a.hi if direction else b.hi < a.hi
            out[-1] = Merged(b.lo if lo else a.lo, b.hi if hi else a.hi,
                             min(a.first, b.first), max(a.last, b.last),
                             b.low_at if lo else a.low_at, b.high_at if hi else a.high_at)
        else:
            direction = a.hi < b.hi
            out.append(b)
    return tuple(out)


def scan(bars):
    return tuple((i, kind, a, b, c) for i, (a, b, c) in
                 enumerate(zip(bars, bars[1:], bars[2:]))
                 if (kind := classify(a.price, b.price, c.price)) in ("顶", "底"))


def extreme(f):
    return f[3].hi if f[1] == "顶" else f[3].lo


def read(fs, i):
    center = next((f for f in fs if f[0] + 1 == i), None)
    return (center is not None, center[1] if center else None,
            extreme(center) if center else None, fs[i] if i < len(fs) else None, len(fs))


def delays(bars, raw, direction=None, nmax=6, noisy=False):
    diffs = [[0] * 5 for _ in range(nmax)]
    trials = [0] * nmax
    histories = 0
    ranges = Counter()
    observer = (lambda h: scan(normalize(h, direction))) if raw else (lambda h: scan(indexed(h, noisy)))
    for n in range(nmax + 1):
        for h in product(bars, repeat=n):
            histories += 1
            f = observer(h)
            pref = [observer(h[:m]) for m in range(1, n + 1)]
            for i, kind, l, m, r in f:
                e = m.hi if kind == "顶" else m.lo
                assert min(l.lo, m.lo, r.lo) <= e <= max(l.hi, m.hi, r.hi)
                ranges[kind] += 1
            for i, k in product(range(n), range(n)):
                if i + k < n:
                    trials[k] += 1
                    before = read(pref[i+k], i)
                    after = read(f, i)
                    for j, (u, v) in enumerate(zip(before, after)):
                        diffs[k][j] += u != v
    print(f"历史 {histories}；扫描值域通过 {dict(ranges)}")
    print("延迟,比较数,位置布尔反例数,种类反例数,极值反例数,全对象反例数,总数反例数")
    for k, (n, d) in enumerate(zip(trials, diffs)):
        print(k, n, *d, sep=",")
    return diffs


def main():
    bars = tuple((a, b) for a in range(3) for b in range(a, 3))
    stats = {dom: Counter() for dom in ("全部", "相邻无包含", "两两无包含")}
    arbitrary = Counter()
    for a, b, c in product(bars, repeat=3):
        pred = shapes(a, b, c)
        label = classify(a, b, c)
        assert len(pred) <= 1 and label == (pred[0] if pred else None)
        adj = not incl(a, b) and not incl(b, c)
        for dom, ok in (("全部", True), ("相邻无包含", adj),
                        ("两两无包含", adj and not incl(a, c))):
            if ok:
                stats[dom][label] += 1
                assert dom == "全部" or label is not None
        if label in ("顶", "底"):
            # 任取字段，不依靠扫描或原始跨度。任取 first 不影响价格。
            l, m, r = indexed((a, b, c), noisy=True)
            for first in (0, 19):
                e = extreme((first, label, l, m, r))
                assert min(l.lo, m.lo, r.lo) <= e <= max(l.hi, m.hi, r.hi)
                assert e == (max(l.hi,m.hi,r.hi) if label == "顶" else min(l.lo,m.lo,r.lo))
                arbitrary[label] += 1
    for dom, count in stats.items():
        print(dom, sum(count.values()), dict(count))
    print("任意分型字段两套左下标，极值检查", dict(arbitrary))
    # 相邻下标的乱填字段与价格独立；前缀比较时直接保持字段原值。
    print("合并历史，规范单点来源")
    diffs = delays(bars, False)
    assert all(diffs[0][:3]) and all(not any(d[:3]) for d in diffs[1:])
    print("合并历史，乱填但合法的元数据")
    delays(bars, False, noisy=True)
    for direction in (True, False):
        print("原始历史，初始方向", "上" if direction else "下")
        delays(bars, True, direction)

    low, high = (0, 0), (1, 1)
    for k in range(65):
        merged = indexed([low] * (k+1) + [high, low])
        assert len(merged) > k
        before, after = read(scan(merged[:k+1]), 0), read(scan(merged), 0)
        assert before[3:] == (None, 0) and after[3] is not None and after[4] == 1
        raw = [low] * (k+2) + [high, low]
        for direction in (True, False):
            pref1 = read(scan(normalize(raw[:k+2], direction)), 1)
            pref0 = read(scan(normalize(raw[:k+1], direction)), 0)
            full = scan(normalize(raw, direction))
            assert pref1[:3] == (False, None, None) and read(full,1)[:3] == (True, "顶", 1)
            assert pref0[3:] == (None, 0) and read(full,0)[3] is not None and read(full,0)[4] == 1
    print("参数族代入 0 至 64：合并序号和总数、原始两策略五种读数均有反例。")
    short = ((0,0), (2,2), (0,0))
    long = short + ((0,1),)
    full_read = [scan(normalize(h, d)) for d in (True,False) for h in (short,long)]
    assert full_read[0] == full_read[2] and full_read[1] == full_read[3]
    assert full_read[0][0][:4] == full_read[1][0][:4]
    assert full_read[0][0][4] != full_read[1][0][4]
    print("原始右根改写：已出现的顶分型种类与极值不改，全对象随右根变。")


if __name__ == "__main__":
    main()
