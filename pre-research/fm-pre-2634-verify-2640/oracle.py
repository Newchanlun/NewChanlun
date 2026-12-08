"""独立口径：计数用容斥，短键用定长笛卡尔积过滤。"""
from itertools import product
from math import comb
from pathlib import Path
import json

def allow(n, m):
    # 第一段向上；动态规划末值，方向相反的路径由排名反射一一对应。
    tail = [1] * m
    for j in range(n):
        tail = [sum(tail[:v] if j % 2 == 0 else tail[v+1:]) for v in range(m)]
    return 2 * sum(tail)

def count(n):
    return sum((-1)**(k-m)*comb(k,m)*allow(n,m)
               for k in range(1,n+2) for m in range(k+1))

def keys(n):
    found = []
    for k in range(2,n+2):
        for a in product(range(k),repeat=n+1):
            if len(set(a)) != k: continue
            if any(u == v for u,v in zip(a,a[1:])): continue
            signs = [u<v for u,v in zip(a,a[1:])]
            if all(u != v for u,v in zip(signs,signs[1:])): found.append(a)
    return sorted(found)

if __name__ == '__main__':
    d = Path(__file__).parent
    counts = [count(i) for i in range(1,10)]
    print("容斥计数", counts)
    (d/'counts.json').write_text(json.dumps(counts))
    for n in range(1,6):
        a = keys(n)
        assert len(a) == counts[n-1]
        (d/f'keys-{n}.json').write_text(json.dumps(a))
