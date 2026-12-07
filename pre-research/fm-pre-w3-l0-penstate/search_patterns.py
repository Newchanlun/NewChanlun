#!/usr/bin/env python3
import random
from dataclasses import dataclass
from collections import Counter

@dataclass(frozen=True)
class APivot:
    first: int
    kind: str
    extreme: int

def better(x, a):
    if x.kind != a.kind: return False
    return (a.extreme < x.extreme) if a.kind == 'top' else (x.extreme < a.extreme)
def eq_ext(x, a):
    return x.kind == a.kind and x.extreme == a.extreme
def prefer(tie, x, a):
    if better(x, a): return True
    if eq_ext(x, a): return (x.first < a.first) if tie == 'earlier' else (a.first < x.first)
    return False

def run_pen_pivots(all_p, edge_set, tie):
    def edge(a, b): return (a.first, b.first) in edge_set
    def link_pivot(prior, x):
        if prior is None: return (x, [])
        first_m, later_rev = prior
        for (m, pref) in [first_m] + later_rev:
            if edge(m, x): return (x, [m] + pref)
        return None
    def rewind_pivots(x, stack):
        if not stack: return None
        p, rest = stack[0], stack[1:]
        if better(x, p[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is not None: return [(m, [])] + rest
            elif rest: return rewind_pivots(x, rest[1:])
        return None
    def step_pivots(stack, x):
        if not stack: return [((x, []), [])]
        a, rest = stack[0], stack[1:]
        if eq_ext(x, a[0][0]):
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
                if eq_ext(x, a) and (nxt is None or edge(x, nxt)):
                    for u in all_p:
                        if edge(u, x):
                            prepend = (u, x); break
                    if prepend is not None: break
        append = None
        if nxt is None:
            for x in [a] + all_p:
                if eq_ext(x, a) and (prior is None or edge(prior, x)):
                    for v in all_p:
                        if edge(x, v):
                            append = (x, v); break
                    if append is not None: break
        if prepend is not None: return [prepend[0], prepend[1]] + rest
        if append is not None: return [append[0], append[1]]
        for x in all_p:
            if prefer(tie, x, a) and (prior is None or edge(prior, x)) and (nxt is None or edge(x, nxt)):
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

rng = random.Random(2026)
tags = Counter()
samples = {}

for _ in range(80000):
    m = rng.randint(5, 8)
    ps = []
    pos = 0
    for _ in range(m):
        pos += rng.randint(1, 4)
        kind = rng.choice(['top', 'bottom'])
        ext = rng.randint(1, 3)
        ps.append(APivot(pos, kind, ext))
    edge_set = set()
    for i in range(m):
        for j in range(i + 1, m):
            a, b = ps[i], ps[j]
            if a.kind == b.kind or a.first + 3 > b.first: continue
            if a.kind == 'bottom' and not (a.extreme < b.extreme): continue
            if a.kind == 'top' and not (b.extreme < a.extreme): continue
            lo_e, hi_e = min(a.extreme, b.extreme), max(a.extreme, b.extreme)
            if any(not (lo_e <= ps[k].extreme <= hi_e) for k in range(i + 1, j)): continue
            if rng.random() < 0.6:
                edge_set.add((a.first, b.first))
    for tie in ['earlier', 'later']:
        p1 = run_pen_pivots(ps[:-1], edge_set, tie)
        p2 = run_pen_pivots(ps, edge_set, tie)
        if p1 and p2 and p2[-1] != p1[-1] and p2[-1] != ps[-1]:
            f, g, h = p1[-1], p2[-1], ps[-1]
            rel = 'BACK' if g.first < f.first else 'FWD'
            key = (tie, rel, f.kind, g.kind, h.kind, g.extreme == h.extreme, g.extreme > h.extreme if g.kind == 'top' else g.extreme < h.extreme)
            tags[key] += 1
            if key not in samples:
                samples[key] = (ps, sorted(edge_set), p1, p2)

print("Summary of jump-to-old patterns (tie, rel, f.kind, g.kind, h.kind, g==h_ext, g_beats_h):")
for k, v in tags.most_common(30):
    print(f"  {k}: {v}")
print("\nInteresting samples (BACK or g_beats_h or g.kind != h.kind):")
for k, (ps, edges, p1, p2) in samples.items():
    if k[1] == 'BACK' or k[6] or k[3] != k[4]:
        print("KEY:", k)
        print("  ps:", ps)
        print("  edges:", edges)
        print("  p1:", p1)
        print("  p2:", p2)
