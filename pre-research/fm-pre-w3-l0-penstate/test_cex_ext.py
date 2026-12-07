#!/usr/bin/env python3
from analyze_jump import *

# Let's construct the EXACT 9-pivot sequence for ('up', 'extending') -> ('down', 'forming')!
# Rule: newPenRule = PenRule(3, 3, False) (needs center_diff >= 3, raw_diff >= 4)
# Tie: 'later'
# Pivots:
#   T_top0  (top, 40, hiAt=10)
#   B1      (bot, 10, loAt=15)  -- edge(T_top0, B1): 10+4<=15 TRUE
#   T_pre   (top, 40, hiAt=0)   -- edge(B1, T_pre): 15+4<=0 FALSE!
#   B2      (bot, 10, loAt=5)   -- edge(T_top0, B2): 10+4<=5 FALSE! edge(T_pre, B2): 0+4<=5 TRUE!
#   x       (top, 30, hiAt=10)  -- edge(B1, x): 15+4<=10 FALSE! edge(B2, x): 5+4<=10 TRUE!
#   B_after (bot, 15, loAt=15)  -- edge(x, B_after): 10+4<=15 TRUE!
#   B_f     (bot, 10, loAt=15)  -- edge(T_top0, B_f): 10+4<=15 TRUE! (joins B1's cluster!)
#   T_mid   (top, 25, hiAt=20)  -- edge(B_f, T_mid): 15+4<=20 TRUE! edge(B1, T_mid): FALSE (x=30>25)!
#   B_end   (bot, 12, loAt=25)  -- edge(T_mid, B_end): 20+4<=25 TRUE!
#   h       (top, 30, hiAt=25)  -- edge(B_end, h): 25+4<=25 FALSE! edge(B1, h): 15+4<=25 TRUE! edge(B2, h): 5+4<=25 TRUE!
#   b       (bar, 20)
#
# Wait: check in p1 whether penRepair already replaces T_top0 with T_pre -> B2 -> x -> B_after!
# Let's check! In p1 = [T_top0(40), B_f(10), T_mid(25), B_end(12)]:
#   - Can T_top0 be replaced by T_pre? edge(T_pre(0), B_f(15)) = TRUE!
#     Wait: if T_top0 is replaced by T_pre, p1 becomes [T_pre(40), B_f(10), T_mid(25), B_end(12)].
#   - Next, can B_f(10) be replaced by B2(10)? NO! Because x(30) > 25 is between B2 and T_mid, so edge(B2, T_mid) = FALSE!
#   - Can anything else in p1 be repaired?
#     Check insert between T_pre(40) and B_f(10): interior has B2(10), x(30)!
#     Wait: edge(T_pre, B2) = TRUE, edge(B2, x) = TRUE, edge(x, B_f) = TRUE?!
#     AHA!! Make edge(x, B_f) = FALSE!!
#     How? Give x hiAt = 12, B_after loAt = 16, B_f loAt = 15!!
#     Check:
#       edge(B2(5), x(12)): 5+4<=12 TRUE
#       edge(B1(15), x(12)): 15+4<=12 FALSE
#       edge(x(12), B_after(16)): 12+4<=16 TRUE
#       edge(x(12), B_f(15)): 12+4<=15 FALSE!! (Blocks interior insert (B2, x) between T_pre and B_f!!)
#       edge(T_top0(10), B_f(15)): 10+4<=15 TRUE!
#       edge(B_f(15), T_mid(20)): 15+4<=20 TRUE!
#     Wait: also check edge(B_after(16), T_mid(20)): 16+4<=20 TRUE? Make B_after loAt = 17 so edge(B_after, T_mid) = FALSE,
#     and edge(B_after(17), h(25)) is ALREADY FALSE because B_f(10) < 15 is between B_after and h!
#     Also check edge(B_after(17), anything after) = FALSE! Just make B_after loAt = 100!!
#     Check: edge(x(12), B_after(100)): 12+4<=100 TRUE!!
#            edge(B_after(100), anything with hiAt <= 25): FALSE!!
#
# Let's build the exact MergedBar sequence (every extra intermediate fractal given lowAt=100, highAt=0 so it's inert)!

# Helper to add point bars; we want clean local fractals at specified indices.
# Let's list (value, lowAt, highAt):
spec = [
    (35, 100, 0),   # 0
    (40, 100, 10),  # 1: T_top0 (first=0, c=1, top, 40, hiAt=10)
    (25, 100, 0),   # 2
    (20, 100, 0),   # 3
    (10, 21,  0),   # 4: B1     (first=3, c=4, bot, 10, loAt=21)  [c=1->4 span 3!]
    (25, 100, 0),   # 5
    (35, 100, 0),   # 6
    (40, 100, 0),   # 7: T_pre  (first=6, c=7, top, 40, hiAt=0)
    (25, 100, 0),   # 8
    (20, 100, 0),   # 9
    (10, 5,   0),   # 10: B2    (first=9, c=10, bot, 10, loAt=5)  [T_pre c=7->10 span 3!]
    (20, 100, 0),   # 11
    (25, 100, 0),   # 12
    (30, 100, 24),  # 13: x     (first=12, c=13, top, 30, hiAt=24) [B2 c=10->13 span 3!]
    (25, 100, 0),   # 14
    (20, 100, 0),   # 15
    (15, 100, 0),   # 16: B_after (first=15, c=16, bot, 15, loAt=100) [x c=13->16 span 3!]
    (18, 100, 0),   # 17: small bounce so B_after is a bottom! (top 18 has hiAt=0 so inert)
    (15, 100, 0),   # 18
    (10, 26,  0),   # 19: B_f   (first=18, c=19, bot, 10, loAt=26)
    (15, 100, 0),   # 20
    (20, 100, 0),   # 21
    (25, 100, 30),  # 22: T_mid (first=21, c=22, top, 25, hiAt=30) [B_f c=19->22 span 3!]
    (20, 100, 0),   # 23
    (15, 100, 0),   # 24
    (12, 35,  0),   # 25: B_end (first=24, c=25, bot, 12, loAt=35) [T_mid c=22->25 span 3!]
    (20, 100, 0),   # 26
    (30, 100, 25),  # 27: h     (first=26, c=27, top, 30, hiAt=25) [B_end c=25->27 span 2 < 3!]
    (20, 100, 0),   # 28: b!
]

bars_all = [MergedBar(Bar(v, v), la, ha) for (v, la, ha) in spec]
bars = bars_all[:-1]
b = bars_all[-1]

r = PenRule(3, 3, False) # newPenRule!
print("IsInclusionFree:", is_inclusion_free(bars_all))
p1 = pen_pivots(r, bars, 'later')
p2 = pen_pivots(r, bars_all, 'later')
s = pen_online_state(r, bars, 'later')
t = pen_online_state(r, bars_all, 'later')
print("p1:", [(x.first, x.kind, x.extreme) for x in p1])
print("p2:", [(x.first, x.kind, x.extreme) for x in p2])
print("s:", s, "-> t:", t)
