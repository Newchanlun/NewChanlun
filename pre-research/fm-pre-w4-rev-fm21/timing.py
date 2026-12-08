from itertools import product
from collections import Counter

# 四个切点表均能在固定的两段交替基底上构造；每节点独立选表，不施加时间单调性。
tables = ((), ((0, 2),), ((0, 1, 2), (0, 2)), ((0, 1), (0, 1), (0, 1)))
histories = [()] + [(a,) for a in range(2)] + list(product(range(2), repeat=2))
future = tuple(tuple(u for u, q in enumerate(histories) if q[:len(h)] == h) for h in histories)
keys = list(product(range(4), range(5)))
cache = {(t, k, j): k < len(rows) and j in rows[k]
         for t, rows in enumerate(tables) for k, j in keys}
out = Counter(dict.fromkeys(('assignments','checks','holds','fail','without_hpos','without_hstable',
                            'high_missing','low_missing_only','holds_strict','holds_same'), 0))
for states in product(range(len(tables)), repeat=len(histories)):
    out['assignments'] += 1
    for j in range(5):
        present = [[cache[t, k, j] for t in states] for k in range(4)]
        for here, ext in enumerate(future):
            pos = [row[here] for row in present]
            stable = [all(row[there] == row[here] for there in ext) for row in present]
            for hi in range(4):
                for lo in range(hi + 1):
                    out['checks'] += 1
                    high_missing = hi >= len(tables[states[here]])
                    low_missing = lo >= len(tables[states[here]])
                    out['high_missing'] += high_missing
                    out['low_missing_only'] += low_missing and not high_missing
                    rhs = pos[lo] and stable[lo]
                    if pos[hi] and stable[hi]:
                        out['holds'] += 1
                        out['holds_same' if lo == hi else 'holds_strict'] += 1
                        out['fail'] += not rhs
                    if stable[hi] and not rhs:
                        out['without_hpos'] += 1
                    if pos[hi] and not rhs:
                        out['without_hstable'] += 1
print(dict(out))
assert out['fail'] == out['low_missing_only'] == 0
