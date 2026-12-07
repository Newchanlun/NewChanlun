#!/usr/bin/env python3
from dataclasses import dataclass
from typing import List, Optional, Tuple

@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

@dataclass(frozen=True)
class MergedBar:
    range: Bar
    lowAt: int
    highAt: int

@dataclass(frozen=True)
class LocalFractal:
    first: int
    left: MergedBar
    middle: MergedBar
    right: MergedBar
    kind: str

    @property
    def center(self) -> int:
        return self.first + 1
    @property
    def extreme(self) -> int:
        return self.middle.range.hi if self.kind == 'top' else self.middle.range.lo
    @property
    def extremeAt(self) -> int:
        return self.middle.highAt if self.kind == 'top' else self.middle.lowAt
    @property
    def range(self) -> Bar:
        return Bar(
            min(self.left.range.lo, self.middle.range.lo, self.right.range.lo),
            max(self.left.range.hi, self.middle.range.hi, self.right.range.hi),
        )

@dataclass(frozen=True)
class PenRule:
    minMergedSpan: int
    minRawSpan: int
    requireDisjointFractal: bool

def strict_up(a: Bar, b: Bar) -> bool:
    return a.lo < b.lo and a.hi < b.hi
def strict_down(a: Bar, b: Bar) -> bool:
    return strict_up(b, a)
def contains(a: Bar, b: Bar) -> bool:
    return a.lo <= b.lo and b.hi <= a.hi
def has_inclusion(a: Bar, b: Bar) -> bool:
    return contains(a, b) or contains(b, a)
def is_inclusion_free(bars: List[MergedBar]) -> bool:
    return all(not has_inclusion(bars[i].range, bars[i+1].range) for i in range(len(bars) - 1))

def classify_triple(a: Bar, b: Bar, c: Bar) -> Optional[str]:
    if strict_up(a, b):
        if strict_up(b, c): return 'rising'
        elif strict_down(b, c): return 'top'
    elif strict_down(a, b):
        if strict_down(b, c): return 'falling'
        elif strict_up(b, c): return 'bottom'
    return None

def scan_local_fractals(bars: List[MergedBar]) -> List[LocalFractal]:
    res = []
    for i in range(len(bars) - 2):
        k = classify_triple(bars[i].range, bars[i+1].range, bars[i+2].range)
        if k in ('top', 'bottom'):
            res.append(LocalFractal(i, bars[i], bars[i+1], bars[i+2], k))
    return res

def valid_pen_pair(r: PenRule, bars: List[MergedBar], a: LocalFractal, b: LocalFractal) -> bool:
    if a.kind == b.kind: return False
    if not (a.first + 3 <= b.first): return False
    if not (a.center + r.minMergedSpan <= b.center): return False
    if not (a.extremeAt + 1 + r.minRawSpan <= b.extremeAt): return False
    if a.kind == 'bottom':
        if not strict_up(a.middle.range, b.middle.range): return False
    else:
        if not strict_up(b.middle.range, a.middle.range): return False
    if r.requireDisjointFractal:
        if a.kind == 'bottom':
            if not strict_up(a.range, b.range): return False
        else:
            if not strict_up(b.range, a.range): return False
    lo_e = min(a.extreme, b.extreme)
    hi_e = max(a.extreme, b.extreme)
    for k in bars[a.center : b.center + 1]:
        if not (lo_e <= k.range.lo and k.range.hi <= hi_e): return False
    return True

def better_extreme(x, a):
    if x.kind != a.kind: return False
    return (a.extreme < x.extreme) if a.kind == 'top' else (x.extreme < a.extreme)
def equal_extreme(x, a):
    return x.kind == a.kind and x.extreme == a.extreme
def prefer_pivot(tie, x, a):
    if better_extreme(x, a): return True
    if equal_extreme(x, a): return (x.first < a.first) if tie == 'earlier' else (a.first < x.first)
    return False

def pen_pivots(r, bars, tie='earlier'):
    all_p = scan_local_fractals(bars)
    def edge(a, b): return valid_pen_pair(r, bars, a, b)
    def link_pivot(prior, x):
        if prior is None: return (x, [])
        first_m, later_rev = prior
        for (m, pref) in [first_m] + later_rev:
            if edge(m, x): return (x, [m] + pref)
        return None
    def rewind_pivots(x, stack):
        if not stack: return None
        p, rest = stack[0], stack[1:]
        if better_extreme(x, p[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is not None: return [(m, [])] + rest
            elif rest: return rewind_pivots(x, rest[1:])
        return None
    def step_pivots(stack, x):
        if not stack: return [((x, []), [])]
        a, rest = stack[0], stack[1:]
        if equal_extreme(x, a[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            return stack if m is None else [(a[0], [m] + a[1])] + rest
        elif x.kind == a[0][0].kind:
            res = rewind_pivots(x, stack)
            return res if res is not None else stack
        else:
            m = link_pivot(a, x)
            if m is not None: return [(m, [])] + stack
            res = rewind_pivots(x, rest)
            return res if res is not None else stack
    stack = []
    for x in all_p: stack = step_pivots(stack, x)
    xs = list(reversed([stack[0][0][0]] + stack[0][0][1])) if stack else []
    def pen_repair(prior, xs):
        if not xs: return None
        a, rest = xs[0], xs[1:]
        nxt = rest[0] if rest else None
        prepend = None
        if prior is None:
            for x in [a] + all_p:
                if equal_extreme(x, a) and (nxt is None or edge(x, nxt)):
                    for u in all_p:
                        if edge(u, x):
                            prepend = (u, x); break
                    if prepend is not None: break
        append = None
        if nxt is None:
            for x in [a] + all_p:
                if equal_extreme(x, a) and (prior is None or edge(prior, x)):
                    for v in all_p:
                        if edge(x, v):
                            append = (x, v); break
                    if append is not None: break
        if prepend is not None: return [prepend[0], prepend[1]] + rest
        if append is not None: return [append[0], append[1]]
        for x in all_p:
            if prefer_pivot(tie, x, a) and (prior is None or edge(prior, x)) and (nxt is None or edge(x, nxt)):
                return [x] + rest
        if nxt is not None:
            interior = [x for x in all_p if a.first < x.first < nxt.first]
            for x in interior:
                if edge(a, x):
                    for y in interior:
                        if edge(x, y) and edge(y, nxt): return [a, x, y] + rest
        rec = pen_repair(a, rest)
        return ([a] + rec) if rec is not None else None
    for _ in range(2 * len(all_p) * len(all_p) + 1):
        ys = pen_repair(None, xs)
        if ys is None: break
        xs = ys
    return xs

def pen_online_state(r, bars, tie='earlier'):
    pivs = pen_pivots(r, bars, tie)
    if not pivs: return None
    f = pivs[-1]
    ahead = 'up' if f.kind == 'bottom' else 'down'
    back = 'down' if ahead == 'up' else 'up'
    after = bars[f.center + 1:]
    beyond = lambda d, p, b: (p < b.range.hi) if d == 'up' else (b.range.lo < p)
    tip = lambda d, b: b.range.hi if d == 'up' else b.range.lo
    d = back if any(beyond(back, f.extreme, b) for b in after) else ahead
    if not after: return (d, 'extending')
    last = after[-1]
    earlier = after[:-1]
    phase = 'extending' if all(beyond(d, tip(d, b), last) for b in earlier) else 'forming'
    return (d, phase)

# Construct the exact scenario!
# We want:
# T1(9) -> B1(4) -> T2(6) -> x(2) -> T3(8) -> h(2)
# where:
#   edge(T1, B1)=True, edge(B1, T2)=True, edge(T2, x)=True
#   edge(x, T3)=False! (e.g. T3 is at x.first + 2? No, T3 needs B1+4 <= T3, and x+3 > T3!
#     WAIT A SECOND!! YOU DON'T EVEN NEED minRawSpan OR requireDisjointFractal!!
#     JUST PUT T3 AT x.center + 2 (so x.first + 3 > T3.first, i.e. edge(x, T3) = FALSE even for oldPenRule on POINT BARS)!!)
# OMG!! CHECK THAT!!
# T1(9) at idx 1
# B1(4) at idx 5
# T2(6) at idx 9
# x(2)  at idx 13  (edge T2 x = True, edge T1 x = True!)
# T3(8) at idx 15  (ONLY 2 bars after x! So edge(x, T3) = False! And B1=5 -> T3=15, edge(B1, T3) = True?
#                   Wait: x(2) is between B1(4) and T3(8) and 2 < 4! So edge(B1, T3) is FALSE because of x(2)!)
# OH! Let's check why edge(B1, T3) failed: x(2) < B1(4)!
# Wait: what if x.low = 2, B1.low = 4 -> B1 can't jump over x(2) to T3(8)!
# So how can T3 jump over x to B1? ONLY if x >= B1!
# Wait: if x >= B1, then h(2) = x >= B1, so h CANNOT rewind B1!!
# AHA!! WAIT A SECOND!!
# THAT'S WHY!!
# Look at the constraint:
# - For edge(B1, T3) to hold across x: we need B1.lo <= x.lo!
# - For h to rewind B1: we need h.lo < B1.lo!
# - For x to replace h (equalExtreme or betterExtreme): we need x.lo <= h.lo!
# - Chain of inequalities: B1.lo <= x.lo <= h.lo < B1.lo -> CONTRADICTION!!

print("WAIT A SECOND! What if T3 did NOT link to B1, instead T3 linked to B0 (which is < x)?!")
# Let's check!
# T0(10) -> B0(1) -> T1(9) -> B1(4) -> T2(6) -> x(2) -> T3(8)?
# Wait: if T3(8) links to B0(1): T3(8) must beat T1(9)! So T3 >= 10!
# Then T3(10) > T1(9), so T1(9) is ALSO popped!
# Then h(2) tries to rewind B0(1): h(2) < B0(1) is FALSE (2 < 1 false)!
# WAIT A SECOND!! WHAT IF WE HAVE `B1` STILL ON STACK AND `x` WAS NEVER POPPED BY `T3`?!
# No, if `x` was NOT popped by `T3`, `x` is STILL on the stack, so `h(2)` hits `x(2)` and cannot rewind `x(2)`!

# WAIT: What if `T3` popped `x(2)` because `x` was BELOW `B1`? No, we just proved `edge(B1, T3)` requires `B1.lo <= x.lo`!
# WAIT A SECOND!! DOES `edge(B1, T3)` REQUIRE `B1.lo <= x.lo`?!
# CHECK `ValidPenPair`:
#   ((bars.drop a.center).take (b.center - a.center + 1)).all (fun k =>
#     min a.extreme b.extreme <= k.range.lo && k.range.hi <= max a.extreme b.extreme)
# YES!! For EVERY bar `k` between `a.center` and `b.center` (INCLUDING `x.middle`!),
#   `a.extreme <= x.middle.range.lo = x.extreme`!!

# HOLD ON! What if `x` was BEFORE `B1`?!
# Can `x` be BEFORE `B1` (and AFTER `T1`)?!
# Let's check!!
# Suppose:
# T1(9) at idx 1
# x(2)  at idx 3  (TOO CLOSE to T1? Wait: if too close to T1, edge(T1, x) = False, so penRepair CANNOT replace h with x either!)
# WAIT: What if `edge(T1, x) = TRUE`, AND YET `x` was NOT chosen when scanning `x`?!
# HOW COULD `x(2)` NOT BE CHOSEN WHEN `T1(9)` WAS ON THE STACK AND `edge(T1, x) = TRUE`?!
# ONLY IF `T1(9)` WAS NOT THE TOP OF THE STACK WHEN `x(2)` WAS SCANNED!!
# E.g., BEFORE `x(2)`, something `B_prev` was ALREADY on top of `T1(9)`...
# Wait: if `B_prev` was on top of `T1(9)` and `x(2)` came:
# - If `x(2) < B_prev`: `x(2)` WOULD rewind `B_prev` and link to `T1(9)`!
# - If `x(2) >= B_prev`: then `B_prev <= x(2)`, and `B1` later can't be > `B_prev`...
# - UNLESS `B_prev` WAS LATER POPPED BY SOMETHING?!
#   How can `B_prev` be popped? By a bottom `< B_prev` (still `< x`), OR by a top `T_mid` that pops `B_prev` AND `T1` (then `T1` is gone too)!
# - WHAT IF `x(2)` WAS SCANNED WHEN `T0_old` (NOT `T1`) WAS TOP OF STACK, AND `T1` WAS CHOSEN LATER? No, `edge(T1, x)` requires `T1.first + 3 <= x.first`, so `T1` was scanned BEFORE `x`!
# - WHAT IF `T1` WAS NOT ON THE STACK WHEN `x` WAS SCANNED, AND LATER `penRepair` REPLACED SOME `T1_old` WITH `T1`?!
#   OHHHHHHHHHHHHHHHH!!!!
#   STOP EVERYTHING!! READ THAT AGAIN!!
#   SUPPOSE `T1_old` (high=9, EARLIER!) WAS ON THE STACK, AND `T1` (high=9, LATER, equalExtreme!) WAS IN `T1_old`'s CLUSTER OR IN `allPivots`!
#   Wait: if `T1_old` was on stack (high=9), then `B1` (low=4) linked to `T1_old`, wait:
#   Why didn't `x(2)` link to `T1_old` when `x(2)` was scanned?!
#   BECAUSE `edge(T1_old, x) = FALSE` (e.g. a bar between `T1_old` and `T1` dipped to `1 < 2`, OR `T1_old.highAt` / `requireDisjointFractal` blocked `edge(T1_old, x)`!)
#   WAIT A SECOND!!
#   CHECK THAT RIGHT NOW!!
#   1. `T1_old(9)` at idx 1, `B_dip(1)`? Wait if a bar between `T1_old` and `T1` dipped to `1`, then `edge(T1_old, B1)` would ALSO fail!
#   2. Instead, block `edge(T1_old, x)` using `T1_old` vs `T1` having DIFFERENT `range` (`requireDisjointFractal = True`) OR `T1_old.highAt` > `T1.highAt` (impossible for normal bars, POSSIBLE for arbitrary `MergedBar`!), OR EVEN FOR NORMAL BARS WITH `requireDisjointFractal = True`:
#      - `T1_old` has `middle.hi = 9`, `left.lo = 3`, `right.lo = 3` -> `T1_old.range = [3, 9]`
#      - `T1` has `middle.hi = 9`, `left.lo = 5`, `right.lo = 5` -> `T1.range = [5, 9]`
#      - `x` has `middle.lo = 2`, `left.hi = 4`, `right.hi = 4` -> `x.range = [2, 4]`
#      - Check `x.range.strictUp T1_old.range` (`[2,4]` strictUp `[3,9]`): `2 < 3` and `4 < 9` = TRUE. Wait we want FALSE!
#      - Flip `lo`! Make `T1_old.range.lo = 2`, `T1.range.lo = 5`, `x.range.lo = 2`:
#        - `x.range.strictUp T1_old.range` (`[2,4]` strictUp `[2,9]`): `2 < 2` is FALSE!! So `edge(T1_old, x) = FALSE`!!
#        - `x.range.strictUp T1.range` (`[2,4]` strictUp `[5,9]`): `2 < 5` and `4 < 9` is TRUE!! So `edge(T1, x) = TRUE`!!
#   3. NOW TRACE WITH `tie = 'later'` (so `penRepair` replaces `T1_old` with `T1`!!):
#      - `T1_old` (top, hi=9, range=[2,9]) at idx 1 -> stack `[T1_old]`
#      - `T1` (top, hi=9, range=[5,9]) at idx 3 -> equalExtreme to `T1_old`! Joins `T1_old`'s cluster as `laterRev`!
#        Wait: `T1` is in `T1_old.laterRev`! So when `x(2)` arrives, `linkPivot (some T1_old) x` tries `T1_old` AND `T1`! It WOULD link `x` to `T1`!
#      - OH! How do we keep `T1` OUT of `T1_old.laterRev`?!
#        Just have `B0(5)` before `T1` (so `T1` doesn't match top of stack? No, `B0(5)` links to `T1_old`? Wait if `T1` is at idx 5, after a bottom `B_small` that didn't link, `T1` still sees `T1_old`!).
#        WAIT: Just make `T1` have `hi = 10`? No, then `T1` rewinds `T1_old`.
#        Make `B_prev` link to `T1_old` BEFORE `T1`!
#        - `T1_old` (hi=9, range=[2,9]) at idx 1
#        - `B_prev` (lo=4, range=[4,6])? Wait `B_prev` needs `4 < 2` false!
#        - Make `T1_old` (hi=9, range=[2,9]), `B_prev` (lo=1, range=[1,6]) -> `edge(T1_old, B_prev) = True`!
#          Wait then `B_prev = 1 < x = 2`, so `h(2)` can't rewind `B_prev`.

# Let's test in Python with a quick exhaustive / structured search on small `allPivots` graphs (abstracting bars first, or testing concrete bars)!
print("Let's test concrete bars with requireDisjointFractal=True and both ties!")
