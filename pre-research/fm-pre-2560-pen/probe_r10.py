#!/usr/bin/env python3
"""
探测第 6 项 R-10（requireDisjointFractal = true 时的 T-U1-2）：
前提：IsInclusionFree bars，r.requireDisjointFractal = true，
     allPivots = scanLocalFractals bars 满足相邻两两 ValidPenPair r bars。
问：是否存在真子列 xs != allPivots 满足旧 S（或强化 S+）？
"""
import random
from r5_step_growth import (
    Bar, MergedBar, PenRule,
    kline_normalize, scan_local_fractals, valid_pen_pair,
    has_inclusion, strict_up
)


def is_inclusion_free(bars):
    return all(not has_inclusion(bars[i].lo, bars[i].hi, bars[i + 1].lo, bars[i + 1].hi)
               for i in range(len(bars) - 1))


def pen_choices_saturated_old(edge_mat, fs, xs):
    n = len(fs)
    for idx, a in enumerate(xs):
        prior = xs[idx - 1] if idx > 0 else None
        nxt = xs[idx + 1] if idx + 1 < len(xs) else None
        can_ext = False
        if prior is None and any(edge_mat[u][a] for u in range(n)):
            can_ext = True
        if nxt is None and any(edge_mat[a][v] for v in range(n)):
            can_ext = True
        if can_ext:
            return False
        # dominated
        for x in range(n):
            if fs[x].kind == fs[a].kind:
                bet = (fs[a].extreme < fs[x].extreme) if fs[a].kind == 'top' else (fs[x].extreme < fs[a].extreme)
                if bet and (prior is None or edge_mat[prior][x]) and (nxt is None or edge_mat[x][nxt]):
                    return False
        # subdivides
        if nxt is not None:
            interior = [x for x in range(n) if fs[a].first < fs[x].first < fs[nxt].first]
            for x in interior:
                if edge_mat[a][x]:
                    for y in interior:
                        if edge_mat[x][y] and edge_mat[y][nxt]:
                            return False
    return True


def pen_choices_saturated_new(edge_mat, fs, xs):
    n = len(fs)
    for idx, a in enumerate(xs):
        prior = xs[idx - 1] if idx > 0 else None
        nxt = xs[idx + 1] if idx + 1 < len(xs) else None
        can_ext = False
        if prior is None:
            for x in range(n):
                if fs[x].kind == fs[a].kind and fs[x].extreme == fs[a].extreme:
                    if (nxt is None or edge_mat[x][nxt]) and any(edge_mat[u][x] for u in range(n)):
                        can_ext = True
                        break
        if not can_ext and nxt is None:
            for x in range(n):
                if fs[x].kind == fs[a].kind and fs[x].extreme == fs[a].extreme:
                    if (prior is None or edge_mat[prior][x]) and any(edge_mat[x][v] for v in range(n)):
                        can_ext = True
                        break
        if can_ext:
            return False
        # dominated
        for x in range(n):
            if fs[x].kind == fs[a].kind:
                bet = (fs[a].extreme < fs[x].extreme) if fs[a].kind == 'top' else (fs[x].extreme < fs[a].extreme)
                if bet and (prior is None or edge_mat[prior][x]) and (nxt is None or edge_mat[x][nxt]):
                    return False
        # subdivides
        if nxt is not None:
            interior = [x for x in range(n) if fs[a].first < fs[x].first < fs[nxt].first]
            for x in interior:
                if edge_mat[a][x]:
                    for y in interior:
                        if edge_mat[x][y] and edge_mat[y][nxt]:
                            return False
    return True


def pen_chain_undominated(edge_mat, fs, xs):
    n = len(fs)
    def beats(x):
        for c in xs:
            if fs[c].kind == fs[x].kind:
                ok = (fs[c].extreme < fs[x].extreme) if fs[c].kind == 'top' else (fs[x].extreme < fs[c].extreme)
                if not ok:
                    return False
        return True
    for u in range(n):
        if beats(u):
            for v in range(n):
                if edge_mat[u][v] and beats(v):
                    return False
    return True


def check_r10(bars, rule):
    if not is_inclusion_free(bars):
        return None
    fs = scan_local_fractals(bars)
    n = len(fs)
    if n < 4:
        return None
    edge_mat = [[valid_pen_pair(rule, bars, fs[i], fs[j]) for j in range(n)] for i in range(n)]
    # Check premise: all adjacent pairs in fs are ValidPenPair
    if not all(edge_mat[i][i + 1] for i in range(n - 1)):
        return None
    # Search for any proper sublist xs != list(range(n)) that is a chain from 0 to n-1 (note endpoints must be 0 and n-1 to not extend!)
    # Actually let's check ALL non-empty chains xs != list(range(n))!
    # DFS chains
    found_old = None
    found_new = None
    def dfs(chain):
        nonlocal found_old, found_new
        if chain and len(chain) < n:
            if pen_choices_saturated_old(edge_mat, fs, chain):
                found_old = list(chain)
                if pen_choices_saturated_new(edge_mat, fs, chain) and pen_chain_undominated(edge_mat, fs, chain):
                    found_new = list(chain)
                    return True
        last = chain[-1] if chain else -1
        for nxt in range(last + 1, n):
            if last == -1 or edge_mat[last][nxt]:
                chain.append(nxt)
                if dfs(chain):
                    return True
                chain.pop()
        return False
    dfs([])
    if found_old or found_new:
        return (n, fs, edge_mat, found_old, found_new)
    return ("OK", n)


def gen_zigzag_bars(rng, num_pivots=6, min_gap=4):
    # Generate inclusion-free variable-width bars with controlled zigzag
    # Build bars with alternating runs of strictUp and strictDown
    bars = []
    lo = rng.randint(5, 15)
    hi = lo + rng.randint(0, 6)
    bars.append(MergedBar(lo, hi, 0, 0, 0, 0))
    direction = 1  # 1 = up, -1 = down
    idx = 1
    for seg in range(num_pivots + 1):
        steps = rng.randint(min_gap, min_gap + 2) if seg > 0 else rng.randint(1, 2)
        for _ in range(steps):
            prev = bars[-1]
            if direction == 1:
                nlo = prev.lo + rng.randint(1, 5)
                nhi = max(prev.hi + 1, nlo) + rng.randint(0, 5)
            else:
                nhi = prev.hi - rng.randint(1, 5)
                nlo = min(prev.lo - 1, nhi) - rng.randint(0, 5)
            bars.append(MergedBar(nlo, nhi, idx, idx, idx, idx))
            idx += 1
        direction *= -1
    return bars


def main():
    rng = random.Random(42)
    rules = [
        PenRule("disjointOld", 4, 0, True),
        PenRule("disjointNew", 3, 3, True),
        PenRule("disjoint30", 3, 0, True),
    ]
    matched = 0
    for trial in range(50000):
        npiv = rng.choice([4, 5, 6, 7])
        gap = rng.choice([3, 4])
        bars = gen_zigzag_bars(rng, npiv, gap)
        for r in rules:
            res = check_r10(bars, r)
            if res is None:
                continue
            matched += 1
            if res[0] != "OK":
                n, fs, em, f_old, f_new = res
                print(f"COUNTEREXAMPLE FOUND! trial={trial}, rule={r.name}, n={n}")
                print("bars:", [(b.lo, b.hi) for b in bars])
                print("fs:", [(f.kind, f.first, f.extreme, f.range_lo, f.range_hi) for f in fs])
                print("found_old:", f_old, "found_new (S+):", f_new)
                if f_new is not None:
                    return
    print(f"Done. Premise-matched cases checked: {matched}, no counterexample found in random search.")


if __name__ == "__main__":
    main()
