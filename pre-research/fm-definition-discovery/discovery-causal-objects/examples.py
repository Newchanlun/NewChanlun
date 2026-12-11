"""点 K 的原始相邻报价实验；两套实现：分组后回看原价包络，及逐拍常数寄存器。"""
from collections import Counter
from fractions import Fraction
from itertools import groupby, product


def sg(x, y):
    return (x > y) - (x < y)


def batch(prices):
    """直接按原始非平边分组。首达并列极值，下一组首边的终点是确认拍。"""
    events = [None] * len(prices)
    if not prices:
        return events
    edges = [(sg(v, u), t) for t, (u, v) in enumerate(zip(prices, prices[1:]), 1) if v != u]
    groups = [list(g) for _, g in groupby(edges, key=lambda e: e[0])]
    left = 0
    bands = []
    for seq, following in zip(groups, groups[1:]):
        d, right = seq[-1]
        confirm = following[0][1]
        band = prices[left:right+1]
        bands.append((min(band), max(band)))
        overlap = "未满三"
        if len(bands) >= 3:
            l = max(b[0] for b in bands[-3:])
            h = min(b[1] for b in bands[-3:])
            overlap = (l,h) if l <= h else None
        events[confirm] = (d,(prices[left],left),(prices[right],right),overlap)
        left = right
    return events


def stream(prices):
    """不存行情或已发布行。此适配器收集输出，只为与独立实验逐拍比对。"""
    rows = []
    d = 0
    c = x = b = k = None
    for i, q in enumerate(prices):
        z = (q,i)
        event = None
        if x is None:
            c = x = z
        elif q != x[0]:
            e = sg(q,x[0])
            if e == d or not d:
                d, x = e, z
            else:
                band = "未满三"
                if k is not None:
                    l,h = (k,min(b,x[0])) if d == 1 else (max(b,x[0]),k)
                    band = (l,h) if l<=h else None
                event = (d,c,x,band)
                k = None if b is None else (min if d == 1 else max)(b,x[0])
                d,c,x,b = e,x,z,c[0]
        rows.append(event)
    return rows, (d,c,x,b,k)


def gates(xs, lo=1, hi=4):
    last, results = 0, []
    for q in xs:
        g = -1 if q <= lo else 1 if q >= hi else 0
        results.append(g if g and last and last != g else 0)
        if g:
            last = g
    return results,last


def last(h, z):
    return batch(h+z)[-1]


def examples():
    A,B=(2,1,2,4,2,3),(2,4,2,1,2,3)
    assert Counter(zip(A,A[1:])) == Counter(zip(B,B[1:]))
    assert gates(A+(4,))[0][-1] == 0 and gates(B+(4,))[0][-1] == 1
    P,Q=(2,6,1,4),(5,6,1,4)
    assert gates(P)[1] == gates(Q)[1] == 1
    assert last(P,(3,)) == (1,(1,2),(4,3),(2,4))
    assert last(Q,(3,)) == (1,(1,2),(4,3),None)
    assert last(Q,(5,3))[-1] == (5,5) and last(Q,(7,3))[-1] == (5,6)
    assert batch(P)[-1] is not None and batch(P)[-1][-1] == "未满三"
    assert last(P,(5,3))[-1] == (2,5)
    G,H=(1,2,3,2,3,2,3),(4,2,3,2,3,2,3)
    assert stream(G)[1] == stream(H)[1]
    assert gates(G+(4,))[0][-1] == 1 and gates(H+(4,))[0][-1] == 0
    T,U=(2,6,1,1,4),(2,6,6,1,4)
    assert last(T,(3,))[1] == (1,2) and last(U,(3,))[1] == (1,3)
    V=(2,4,6,1,4)
    assert stream(U)[1] == stream(V)[1] and last(U,(7,3)) == last(V,(7,3))
    assert U.index(6) != V.index(6)
    M,N=(2,3,4,2,3,2),(2,Fraction(7,2),4,2,3,2)
    assert stream(M) == stream(N)
    print("原边词袋相同，加4的异门增量 (甲,乙) =",gates(A+(4,))[0][-1],gates(B+(4,))[0][-1])
    print("同末门/同活动片，续3的几何读数 =",last(P,(3,))[-1],last(Q,(3,))[-1])
    print("同一折返商而末门不同，加4 =",gates(G+(4,))[0][-1],gates(H+(4,))[0][-1])
    print("同价状态而活动起拍不同 =",last(T,(3,))[1],last(U,(3,))[1])
    n=0
    for m in range(8):
        for h in product(range(1,5),repeat=m):
            assert batch(h) == stream(h)[0], h
            n += 1
    print(f"独立原价实验与在线输出逐拍一致：四个价位、长度0到7，共{n}带（含平台）。")


if __name__ == "__main__":
    examples()
