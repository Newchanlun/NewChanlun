#!/usr/bin/env python3
from analyze_jump import *

# Let's construct concrete MergedBars realizing:
#   B1 (bottom, ext=1, lowAt=10)
#   T1 (top, ext=2, highAt=0)
#   T2 (top, ext=2, highAt=20)
#   B2 (bottom, ext=1, lowAt=1)
#   T3 (top, ext=3, highAt=10)
#   T4 (top, ext=3, highAt=20)
# Rule: PenRule(minMergedSpan=4, minRawSpan=3, requireDisjointFractal=False) (or newPenRule = PenRule(3, 3, False))
# Wait: we need:
#   edge(B1, T2) = True  -> B1.lowAt + 4 <= T2.highAt (10+4=14 <= 20 OK)
#   edge(B1, T3) = False -> B1.lowAt + 4 <= T3.highAt (10+4=14 <= 10 FALSE!)
#   edge(B1, T4) = True  -> B1.lowAt + 4 <= T4.highAt (10+4=14 <= 20 OK)
#   edge(T1, B2) = True  -> T1.highAt + 4 <= B2.lowAt! WAIT: we need T1.highAt=0, B2.lowAt=4!
#   edge(B2, T3) = True  -> B2.lowAt + 4 <= T3.highAt (4+4=8 <= 10 OK!)
#   edge(B2, T4) = True  -> B2.lowAt + 4 <= T4.highAt (4+4=8 <= 20 OK!)
#   edge(T2, B2) = False -> T2.highAt + 4 <= B2.lowAt (20+4=24 <= 4 FALSE!)
#   edge(B1, T1) = False -> B1.first + 3 > T1.first (e.g. T1.first = B1.first + 2)
#
# Let's build the exact price sequence!
# Indices (0-based):
# 0: 2
# 1: 1  <- B1 (first=0, center=1, bottom, ext=1, lowAt=10)
# 2: 2  <- T1? Wait: if 0:2, 1:1, 2:2, 3:1 then T1 is at first=1, center=2 (2:2 is top!)
# Let's check B1(first=0, c=1, ext=1), T1(first=1, c=2, ext=2):
#   Wait: we need T2 at first >= 3 (so B1.first + 3 <= T2.first), and for newPenRule (minMergedSpan=3):
#   B1.center = 1, T2.center >= 4!
# Let's lay out prices (point bars v, v):
# idx 0: 2
# idx 1: 1  (B1: first=0, c=1, lo=1, lowAt=10)
# idx 2: 2  (T1: first=1, c=2, hi=2, highAt=0)
# idx 3: 1  (wait: that's a bottom of ext=1 at c=3! We don't want an extra bottom with edge to T1 or T2!)
# Better: make the dip between T1 and T2 NOT equal to 1? No, prices only need integers, use scale x10:
# B1=10, T1=20, dip=15, T2=20, B2=10, T3=30, dip2=15, T4=30, b=20!
# Let's trace indices:
#  0: 20 (lowAt=0, highAt=0)
#  1: 10 (lowAt=10, highAt=0)   -> B1 (first=0, c=1, bottom, ext=10)
#  2: 20 (lowAt=0, highAt=0)    -> T1 (first=1, c=2, top, ext=20)
#  3: 15 (lowAt=100, highAt=0)  -> b_mid (first=2, c=3, bottom, ext=15, lowAt=100 so no outgoing edges)
#  4: 20 (lowAt=0, highAt=20)   -> T2 (first=3, c=4, top, ext=20)  [B1.c=1, T2.c=4, span=3 >= 3!]
#  5: 15 (lowAt=0, highAt=0)
#  6: 10 (lowAt=4, highAt=0)    -> B2 (first=5, c=6, bottom, ext=10) [T1.c=2, B2.c=6, span=4 >= 3! T1.hiAt=0, B2.loAt=4, 0+4<=4!]
#  7: 15 (lowAt=0, highAt=0)
#  8: 25 (lowAt=0, highAt=0)
#  9: 30 (lowAt=0, highAt=10)   -> T3 (first=8, c=9, top, ext=30) [B2.c=6, T3.c=9, span=3! B2.loAt=4, T3.hiAt=10, 4+4<=10! B1.loAt=10, 10+4<=10 FALSE!]
# 10: 15 (lowAt=100, highAt=0)  -> dip2 (first=9, c=10, bottom, ext=15)
# 11: 30 (lowAt=0, highAt=20)   -> T4 (first=10, c=11, top, ext=30) [B1.loAt=10, T4.hiAt=20, 10+4<=20 TRUE!]
# 12: 20 (lowAt=0, highAt=0)    -> b!

spec = [
    (20, 0, 0),
    (10, 10, 0),   # 1: B1
    (20, 0, 0),    # 2: T1
    (15, 100, 0),  # 3: dip
    (20, 0, 20),   # 4: T2
    (15, 0, 0),    # 5
    (10, 4, 0),    # 6: B2
    (15, 0, 0),    # 7
    (25, 0, 0),    # 8
    (30, 0, 10),   # 9: T3
    (15, 100, 0),  # 10: dip2
    (30, 0, 20),   # 11: T4
    (20, 0, 0),    # 12: b
]

bars_all = [MergedBar(Bar(v, v), la, ha) for (v, la, ha) in spec]
bars = bars_all[:-1]
b = bars_all[-1]

r = PenRule(3, 3, False) # newPenRule!
print("IsInclusionFree:", is_inclusion_free(bars_all))
p1 = pen_pivots(r, bars, 'earlier')
p2 = pen_pivots(r, bars_all, 'earlier')
s = pen_online_state(r, bars, 'earlier')
t = pen_online_state(r, bars_all, 'earlier')
print("p1:", [(x.first, x.kind, x.extreme) for x in p1])
print("p2:", [(x.first, x.kind, x.extreme) for x in p2])
print("s:", s, "-> t:", t)
