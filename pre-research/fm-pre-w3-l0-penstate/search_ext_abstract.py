#!/usr/bin/env python3
import random
from dataclasses import dataclass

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

# Search specifically for h = top, p2[-1] != p1[-1], p2[-1] != h,
# AND every top between f and h has extreme < h.extreme!
# Also allow non-enforced range on edges? NO, range containment is ALWAYS true in ValidPenPair!
rng = random.Random(7777)
hits = 0
for trial in range(400000):
    m = rng.randint(5, 9)
    ps = []
    pos = 0
    for i in range(m - 1):
        pos += rng.choice([1, 2, 3, 4])
        kind = 'top' if rng.random() < 0.5 else 'bottom'
        ext = rng.randint(1, 4)
        ps.append(APivot(pos, kind, ext))
    # Last pivot h is ALWAYS top!
    pos += rng.choice([1, 2, 3, 4])
    h_ext = rng.choice([3, 4])
    ps.append(APivot(pos, 'top', h_ext))

    cand_edges = []
    for i in range(m):
        for j in range(i + 1, m):
            a, b = ps[i], ps[j]
            if a.kind == b.kind or a.first + 3 > b.first: continue
            if a.kind == 'bottom' and not (a.extreme < b.extreme): continue
            if a.kind == 'top' and not (b.extreme < a.extreme): continue
            lo_e, hi_e = min(a.extreme, b.extreme), max(a.extreme, b.extreme)
            if any(not (lo_e <= ps[k].extreme <= hi_e) for k in range(i + 1, j)): continue
            cand_edges.append((a.first, b.first))
    if len(cand_edges) < 4:
        continue
    p_keep = rng.choice([0.5, 0.7, 0.85])
    edge_set = {e for e in cand_edges if rng.random() < p_keep}
    for tie in ('earlier', 'later'):
        p1 = run_pen_pivots(ps[:-1], edge_set, tie)
        p2 = run_pen_pivots(ps, edge_set, tie)
        if p1 and p2 and p2[-1] != p1[-1] and p2[-1] != ps[-1]:
            f, g, h = p1[-1], p2[-1], ps[-1]
            # Check extending condition: every top strictly between f and h has ext < h.ext
            if any(x.kind == 'top' and f.first < x.first < h.first and x.extreme >= h.extreme for x in ps):
                continue
            # Also if f is bottom, s.dir='up' means no pivot after f has ext < f.ext (Wait: could be bar, here check pivots)
            if f.kind == 'bottom' and any(x.extreme < f.extreme for x in ps if f.first < x.first < h.first):
                continue
            # Check g condition: either (g.kind == 'top' and g.first < f.first and g.extreme >= h.extreme)
            # or (g.kind == 'bottom' and any pivot after g has ext < g.extreme -- or we can insert a dip bar!)
            if g.kind == 'top' and not (g.first < f.first and g.extreme >= h.extreme):
                continue
            hits += 1
            print(f"HIT #{hits}! tie={tie} f={f} g={g} h={h}")
            print("  ps:", ps)
            print("  edges:", sorted(edge_set))
            print("  p1:", p1)
            print("  p2:", p2)
            if hits >= 5:
                raise SystemExit(0)

print(f"Done 400k trials: hits = {hits}")
