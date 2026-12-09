#!/usr/bin/env python3
"""
Exact Python mirror of formal_math/Chan/Defs/Base/Segment.lean (baseline df15b54b2f)
for bounded exhaustive exploration of FM-33 (#2696) items 2, 3, 4, 5, 6, 7.
"""
from dataclasses import dataclass
from typing import List, Optional, Tuple
import itertools
import random

# Directions: 'up' or 'down'
def flip(d: str) -> str:
    return 'down' if d == 'up' else 'up'

def advances(d: str, a: int, b: int) -> bool:
    return (a < b) if d == 'up' else (b < a)

@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

def bar_contains(a: Bar, b: Bar) -> bool:
    return a.lo <= b.lo and b.hi <= a.hi

def has_inclusion(a: Bar, b: Bar) -> bool:
    return bar_contains(a, b) or bar_contains(b, a)

def strict_up(a: Bar, b: Bar) -> bool:
    return a.lo < b.lo and a.hi < b.hi

def strict_down(a: Bar, b: Bar) -> bool:
    return b.lo < a.lo and b.hi < a.hi

def overlaps_list(a: Bar, bs: List[Bar]) -> bool:
    lo = a.lo
    hi = a.hi
    for b in bs:
        if b.lo > lo: lo = b.lo
        if b.hi < hi: hi = b.hi
    return lo <= hi

def merge_pair(d: str, a: Bar, b: Bar) -> Bar:
    if d == 'up':
        return Bar(max(a.lo, b.lo), max(a.hi, b.hi))
    else:
        return Bar(min(a.lo, b.lo), min(a.hi, b.hi))

def classify_triple(a: Bar, b: Bar, c: Bar) -> Optional[str]:
    if strict_up(a, b) and strict_down(b, c):
        return 'top'
    if strict_down(a, b) and strict_up(b, c):
        return 'bottom'
    return None

def has_feature_gap(a: Bar, b: Bar) -> bool:
    return a.hi < b.lo or b.hi < a.lo

@dataclass(frozen=True)
class Pen:
    dir: str
    start_val: int
    stop_val: int
    idx_start: int  # synthetic first index for splicePen? check
    idx_stop: int

    @property
    def range(self) -> Bar:
        return Bar(min(self.start_val, self.stop_val), max(self.start_val, self.stop_val))

def pens_from_vertices(verts: List[int], start_dir: Optional[str] = None) -> List[Pen]:
    """Build valid alternating linked geometric pens from vertex list."""
    pens = []
    for i in range(len(verts) - 1):
        a, b = verts[i], verts[i+1]
        assert a != b, f"Equal adjacent vertices at {i}: {a}"
        d = 'up' if b > a else 'down'
        if i > 0:
            assert d != pens[-1].dir, f"Non-alternating at {i}"
        elif start_dir is not None:
            assert d == start_dir
        pens.append(Pen(d, a, b, 4*i, 4*(i+1)))
    return pens

def push_feature(d: str, e: Bar, stack: List[Bar]) -> List[Bar]:
    stack = list(stack)
    while stack:
        a = stack[-1]
        if has_inclusion(a, e):
            stack.pop()
            e = merge_pair(d, a, e)
        else:
            break
    stack.append(e)
    return stack

def feature_seq(d: str, pens: List[Pen]) -> List[Bar]:
    return [p.range for p in pens if p.dir != d]

def std_feature_seq(d: str, xs: List[Bar]) -> List[Bar]:
    stack: List[Bar] = []
    for e in xs:
        stack = push_feature(d, e, stack)
    return stack

def recent_feature_turn(d: str, stack: List[Bar]) -> bool:
    # stack has oldest at 0, newest at -1
    if len(stack) < 3:
        return False
    a, b, c = stack[-3], stack[-2], stack[-1]
    want = 'top' if d == 'up' else 'bottom'
    return classify_triple(a, b, c) == want

def observe_break_main(d: str, kind: str, tip: int, base: int,
                       same_side: List[Bar], second: List[Bar],
                       first_turn: bool, second_turn: bool,
                       ps: List[Pen]) -> Optional[str]:
    u = list(same_side)
    v = list(second)
    ft = first_turn
    st = second_turn
    for p in ps:
        price = p.stop_val
        e = p.range
        if kind == 'noGap' and advances(d, tip, price):
            return None
        if p.dir != d:
            u = push_feature(d, e, u)
        if p.dir == d:
            v = push_feature(flip(d), e, v)
        if not ft and len(u) >= 2:
            m, r = u[0], u[1]
            if (d == 'up' and strict_down(m, r)) or (d == 'down' and strict_up(m, r)):
                ft = True
        if not st and recent_feature_turn(flip(d), v):
            st = True
        if kind == 'noGap':
            if p.dir != d and (ft or (p.start_val == tip and advances(flip(d), base, price))):
                return 'noGap'
        else:
            if ft and st:
                return 'secondFractal'
            elif advances(d, tip, price):
                return None
    return None

def observe_break_nonmain(d: str, kind: str, tip: int, base: int,
                          same_side: List[Bar], second: List[Bar],
                          first_turn: bool, second_turn: bool,
                          ps: List[Pen]) -> Optional[str]:
    u = list(same_side)
    v = list(second)
    ft = first_turn
    st = second_turn
    for p in ps:
        price = p.stop_val
        e = p.range
        if advances(d, tip, price):
            return None
        if p.dir != d:
            u = push_feature(d, e, u)
        if p.dir == d:
            v = push_feature(flip(d), e, v)
        if not ft and len(u) >= 2:
            m, r = u[0], u[1]
            if (d == 'up' and strict_down(m, r)) or (d == 'down' and strict_up(m, r)):
                ft = True
        if not st and recent_feature_turn(flip(d), v):
            st = True
        if kind == 'noGap':
            if p.dir != d and advances(flip(d), base, price) and (ft or p.start_val == tip):
                return 'noGap'
        else:
            if ft and st:
                return 'secondFractal'
    return None

def segment_break(cfg: str, d: str, before: List[Pen], after: List[Pen]) -> Optional[str]:
    std = std_feature_seq(d, feature_seq(d, before))
    if not std or len(after) < 3:
        return None
    l = std[-1]
    f, s, t = after[0], after[1], after[2]
    if f.dir == d or s.dir != d or t.dir == d or not overlaps_list(f.range, [s.range, t.range]):
        return None
    tip = f.start_val
    base = f.stop_val
    left_tip = l.hi if d == 'up' else l.lo
    if not advances(d, left_tip, tip):
        return None
    m = f.range
    mode = 'secondFractal' if has_feature_gap(l, m) else 'noGap'
    if cfg == 'main':
        return observe_break_main(d, mode, tip, base, [m], [], False, False, after[1:])
    elif mode == 'noGap' and cfg in ('any_each', 'any_ext'):
        if advances(d, tip, s.stop_val) or advances(d, tip, t.stop_val):
            return None
        return 'noGap'
    else:
        return observe_break_nonmain(d, mode, tip, base, [m], [], False, False, after[1:])

def valid_seg_chunk(chunk: List[Pen]) -> bool:
    if len(chunk) < 3 or len(chunk) % 2 == 0:
        return False
    if not overlaps_list(chunk[0].range, [chunk[1].range, chunk[2].range]):
        return False
    for i in range(len(chunk) - 1):
        if chunk[i].dir == chunk[i+1].dir or chunk[i].stop_val != chunk[i+1].start_val:
            return False
    return advances(chunk[0].dir, chunk[0].start_val, chunk[-1].stop_val)

def splice_pen(f: Pen, p: Pen) -> Optional[Pen]:
    if f.dir == p.dir and f.idx_start + 3 <= p.idx_stop:
        return Pen(f.dir, f.start_val, p.stop_val, f.idx_start, p.idx_stop)
    return None

def mark_first_absorb(d: str, tip: int, base: int, L: int, ps: List[Pen]) -> int:
    last = 0
    for idx, p in enumerate(ps, start=1):
        if p.dir != d:
            if (p.start_val != tip and advances(flip(d), L, p.stop_val)) or \
               (p.start_val == tip and advances(flip(d), base, p.stop_val)):
                return last
            elif advances(d, L, p.stop_val) or p.stop_val == L:
                L = p.stop_val
                last = idx
    return last

def edit_confirm_once(j: int, ps: List[Pen]) -> Tuple[List[Pen], int]:
    if j >= len(ps):
        return ps, 0
    if j + 2 < len(ps):
        a = ps[j]
        b = ps[j+2]
        if bar_contains(a.range, b.range):
            g = splice_pen(a, b)
            if g is not None:
                return ps[:j] + [g] + ps[j+3:], 2
    return ps, 0

def at_time_main(ps: List[Pen]):
    if not ps:
        return None
    a = ps[0]
    for n in range(3, len(ps), 2):
        chunk = ps[:n]
        after = ps[n:]
        r = segment_break('main', a.dir, chunk, after)
        if r is not None and valid_seg_chunk(chunk) and after:
            f = after[0]
            rest = after[1:]
            k = len(rest)
            if r == 'noGap':
                j = mark_first_absorb(a.dir, f.start_val, f.stop_val, f.stop_val, rest[:k])
                if j == 0:
                    head, extra = f, 0
                else:
                    if j >= len(after):
                        continue
                    g = splice_pen(f, after[j])
                    if g is None:
                        continue
                    head, extra = g, j
            else:
                head, extra = f, 0
            return (n, r, k, head, extra)
    return None

def segment_trace_main(orig: List[Pen], start: int = 0) -> List[Tuple[int, int, Optional[str]]]:
    """Return list of (firstPen, endPen_excl, endedBy) on orig."""
    remaining = orig[start:]
    pos = lambda v: start + v
    out = []
    rest = remaining
    fuel = len(remaining)
    while fuel > 0:
        fuel -= 1
        win = None
        for pref_len in range(len(rest) + 1):
            w = at_time_main(rest[:pref_len])
            if w is not None:
                win = w
                break
        if win is None:
            sizes = list(range(3, len(rest) + 1, 2))
            chosen = None
            for n in reversed(sizes):
                if valid_seg_chunk(rest[:n]):
                    chosen = n
                    break
            if chosen is not None:
                s0, e0 = pos(0), pos(chosen)
                if valid_seg_chunk(orig[s0:e0]):
                    out.append((s0, e0, None))
            break
        else:
            n, r, k, head, extra = win
            s0, e0 = pos(0), pos(n)
            if valid_seg_chunk(orig[s0:e0]):
                out.append((s0, e0, r))
            tail = [head] + rest[n + 1 + extra:]
            if r == 'noGap':
                qs, h = edit_confirm_once(k - extra, tail)
            else:
                qs, h = tail, 0
            old_pos = pos
            pos = (lambda op, n, extra, k, h: lambda v: op(n + v + (extra if v > 0 else 0) + (h if v > k - extra else 0)))(old_pos, n, extra, k, h)
            rest = qs
    return out

def is_extreme_vertex(d: str, chunk: List[Pen]) -> bool:
    if not chunk: return False
    last = chunk[-1]
    for q in chunk[:-1]:
        if q.dir == d and not advances(d, q.stop_val, last.stop_val):
            return False
    return True

def segment_trace_nonmain(cfg: str, orig: List[Pen], start: int = 0) -> List[Tuple[int, int, Optional[str]]]:
    rest = orig[start:]
    i = start
    out = []
    fuel = len(rest)
    while fuel > 0 and rest:
        fuel -= 1
        p = rest[0]
        sizes = list(range(3, len(rest) + 1, 2))
        confirmed = None
        for n in sizes:
            chunk = rest[:n]
            if cfg in ('third_ext', 'any_ext') and not is_extreme_vertex(p.dir, chunk):
                continue
            r = segment_break(cfg, p.dir, chunk, rest[n:])
            if r is not None and valid_seg_chunk(chunk):
                confirmed = (i, i + n, r)
                break
        if confirmed is not None:
            out.append(confirmed)
            n = confirmed[1] - confirmed[0]
            i += n
            rest = rest[n:]
        else:
            for n in reversed(sizes):
                if valid_seg_chunk(rest[:n]):
                    out.append((i, i + n, None))
                    break
            break
    return out

def gen_alt_chains(max_price: int, length: int, start_up: bool = True):
    """Generate all alternating vertex chains of `length` pens (length+1 vertices) in 0..max_price."""
    def rec(cur: List[int], want_up: bool):
        if len(cur) == length + 1:
            yield cur
            return
        last = cur[-1]
        if want_up:
            for nxt in range(last + 1, max_price + 1):
                cur.append(nxt)
                yield from rec(cur, False)
                cur.pop()
        else:
            for nxt in range(0, last):
                cur.append(nxt)
                yield from rec(cur, True)
                cur.pop()
    for v0 in range(max_price + 1):
        yield from rec([v0], start_up)

def exp_5b_destroyed_by_segment():
    print("=== EXP 5b: Does every confirmed segment have a following segment? ===")
    for cfg in ['main', 'third_ext', 'any_each', 'any_ext']:
        viol_no_next = 0
        viol_witness = None
        checked = 0
        for L in range(6, 12):
            for verts in gen_alt_chains(4, L, True):
                pens = pens_from_vertices(verts)
                tr = segment_trace_main(pens, 0) if cfg == 'main' else segment_trace_nonmain(cfg, pens, 0)
                checked += 1
                if tr and tr[-1][2] is not None:
                    viol_no_next += 1
                    if viol_witness is None:
                        viol_witness = (verts, tr)
        # Random longer chains
        rng = random.Random(42)
        for _ in range(10000):
            L = rng.randint(6, 20)
            verts = [rng.randint(0, 8)]
            up = True
            for _i in range(L):
                if up:
                    if verts[-1] == 8: verts[-1] = 7
                    verts.append(rng.randint(verts[-1] + 1, 8))
                else:
                    if verts[-1] == 0: verts[-1] = 1
                    verts.append(rng.randint(0, verts[-1] - 1))
                up = not up
            # repair if broken
            ok = all((verts[j+1] > verts[j] if j % 2 == 0 else verts[j+1] < verts[j]) for j in range(L))
            if not ok: continue
            pens = pens_from_vertices(verts)
            tr = segment_trace_main(pens, 0) if cfg == 'main' else segment_trace_nonmain(cfg, pens, 0)
            checked += 1
            if tr and tr[-1][2] is not None:
                viol_no_next += 1
                if viol_witness is None:
                    viol_witness = (verts, tr)
        print(f"  cfg={cfg:10s}: checked={checked}, last_is_confirmed_count={viol_no_next}, witness={viol_witness}")

def exp_4a_different_starts():
    print("\n=== EXP 4a: Different start indices convergence test ===")
    # Search for periodic sequences where start=0 and start=1 (or 2, 3) produce many confirmed segs with disjoint cuts
    rng = random.Random(123)
    best = None
    # Try repeating patterns of even length (period 4, 6, 8, 10)
    for period in [4, 6, 8, 10]:
        for _ in range(3000):
            # generate a repeating vertex pattern v_0, ..., v_{period-1} with v_0 < v_1 > v_2 ... > v_{period} = v_0
            # or drifting by delta > 0
            delta = rng.choice([0, 1, 2, 3])
            pat = [0]
            up = True
            ok = True
            for step in range(period):
                if step == period - 1:
                    nxt = delta
                    if (up and nxt <= pat[-1]) or (not up and nxt >= pat[-1]):
                        ok = False; break
                else:
                    if up:
                        nxt = pat[-1] + rng.randint(1, 5)
                    else:
                        nxt = pat[-1] - rng.randint(1, 5)
                pat.append(nxt)
                up = not up
            if not ok: continue
            # Tile 8 times
            verts = [pat[0]]
            for rep in range(8):
                base = rep * delta
                for v in pat[1:]:
                    verts.append(base + v)
            pens = pens_from_vertices(verts)
            t0 = segment_trace_main(pens, 0)
            c0 = [s for s in t0 if s[2] is not None]
            if len(c0) < 5: continue
            for st in [1, 2, 3]:
                ts = segment_trace_main(pens, st)
                cs = [s for s in ts if s[2] is not None]
                if len(cs) < 5: continue
                cuts0 = set(s[1] for s in c0)
                cutss = set(s[1] for s in cs)
                if cuts0.isdisjoint(cutss):
                    print(f"  FOUND PERIODIC DISJOINT! period={period}, delta={delta}, pat={pat}, st={st}")
                    print(f"    t0 confirmed ({len(c0)}): {c0[:8]}")
                    print(f"    t{st} confirmed ({len(cs)}): {cs[:8]}")
                    # Test 20 reps to be sure it stays disjoint!
                    verts20 = [pat[0]]
                    for rep in range(20):
                        base = rep * delta
                        for v in pat[1:]:
                            verts20.append(base + v)
                    pens20 = pens_from_vertices(verts20)
                    c0_20 = [s for s in segment_trace_main(pens20, 0) if s[2] is not None]
                    cs_20 = [s for s in segment_trace_main(pens20, st) if s[2] is not None]
                    inter = set(s[1] for s in c0_20) & set(s[1] for s in cs_20)
                    print(f"    20 reps: len(c0)={len(c0_20)}, len(cs)={len(cs_20)}, cut_intersection={inter}")
                    if not inter:
                        best = (period, delta, pat, st)
                        break
            if best: break
        if best: break

def exp_3_pending_case2_chains():
    print("\n=== EXP 3: Pending Case-2 chains on discrete price grid 0..M ===")
    # Definition check:
    # A pending case-2 chain of depth m is a sequence of candidate split indices
    # 0 < i_1 < i_2 < ... < i_m (with i_1 >= 3 odd, i_{t+1} - i_t >= 3 odd)
    # on an alternating linked pen list `pens` such that for each t = 1..m:
    #   let d_t be the direction of pen i_{t-1} (with i_0 = 0),
    #   chunk_t = pens[i_{t-1} : i_t], after_t = pens[i_t :]
    #   1) chunk_t is a valid segment chunk (overlapsList, odd >= 3, advances)
    #   2) at split i_t, segmentBreak enters mode == 'secondFractal':
    #      stdFeatureSeq(d_t, chunk_t) has last l, after_t has >= 3 pens f,s,t with overlaps,
    #      advances(d_t, leftTip, tip), AND hasFeatureGap(l, f.range)
    #   3) It is PENDING (not revoked, not confirmed):
    #      on after_t, observe_break_main returns None AND NO pen in after_t[1:] advances beyond tip!
    # Wait: what if we also check whether after_t can be just >= 1 pen for the last element?
    # Let's test BOTH:
    #   (a) full entry at every i_t (after_t has >= 3 pens, overlaps, gap, not revoked, not confirmed)
    #   (b) step-by-step gap chain: at each i_t (t=1..m), l_t = last stdFeature of pens[i_{t-1}:i_t],
    #       f_t = pens[i_t], hasFeatureGap(l_t, f_t), advances(d_t, leftTip, tip_t),
    #       and no pen after i_t advances beyond tip_t (not revoked), and observeBreakMain is None.

    def check_chain_max_depth(pens: List[Pen], require_3_after_last: bool = True) -> Tuple[int, List[int]]:
        n = len(pens)
        # Precompute for each (s, e) whether it can be a pending case-2 break starting at s, breaking at e
        # Wait: at e, we need after = pens[e:], so it depends on e and the suffix pens[e:].
        memo = {}
        def dfs(s: int) -> Tuple[int, List[int]]:
            if s in memo: return memo[s]
            best_d = 0
            best_path = []
            if s >= n:
                return (0, [])
            d = pens[s].dir
            for e in range(s + 3, n, 2):
                chunk = pens[s:e]
                after = pens[e:]
                if not valid_seg_chunk(chunk):
                    continue
                if require_3_after_last and len(after) < 3:
                    continue
                if not after:
                    continue
                std = std_feature_seq(d, feature_seq(d, chunk))
                if not std:
                    continue
                l = std[-1]
                f = after[0]
                if f.dir == d:
                    continue
                if len(after) >= 3:
                    if not overlaps_list(f.range, [after[1].range, after[2].range]):
                        continue
                tip = f.start_val
                base = f.stop_val
                left_tip = l.hi if d == 'up' else l.lo
                if not advances(d, left_tip, tip):
                    continue
                if not has_feature_gap(l, f.range):
                    continue
                # Check not revoked: no pen in after[1:] has advances(d, tip, p.stop_val)
                if any(advances(d, tip, p.stop_val) for p in after[1:]):
                    continue
                # Check not confirmed: observe_break_main returns None
                if observe_break_main(d, 'secondFractal', tip, base, [f.range], [], False, False, after[1:]) is not None:
                    continue
                sub_d, sub_p = dfs(e)
                if 1 + sub_d > best_d:
                    best_d = 1 + sub_d
                    best_path = [e] + sub_p
            memo[s] = (best_d, best_path)
            return memo[s]
        return dfs(0)

    # First test a direct constructive chain in Q (scaled to integers) to see how many price levels each depth needs!
    # Try building depth 1, 2, 3, 4 on integer grid!
    for depth_target in [1, 2, 3, 4]:
        # Constructive nested case-2 chain:
        # Seg 0 (up): 0 -> 100 -> 10 -> 1000. last feature = [10, 100], tip = 1000.
        # Need gap with f1: f1 goes 1000 -> y1 where y1 > 100!
        # Wait! From 1000 down, to form seg 1 (down, 3 pens) and break with gap at i_2:
        #   f1: 1000 -> 600 (gap with [10, 100] since 100 < 600!)
        #   s1: 600 -> 800
        #   t1: 800 -> 200  (3 pens 1000->600->800->200: overlaps [600, 800], advances down 1000->200!)
        #   Now seg 1's last feature is s1 = [600, 800], leftTip (down) = 600 > tip2 = 200!
        #   Wait: at i_2 (tip2 = 200), f2 goes UP: 200 -> y2.
        #   For gap with s1 = [600, 800], we need y2 < 600! Say f2: 200 -> 400!
        #   Wait: does seg 1's second feature sequence (up pens after i_1) already form a bottom fractal?
        #   Up pens after i_1: s1 = [600, 800], f2 = [200, 400], ...
        #   Hold on! Let's check what happens if we continue nesting!
        pass

    # Let's build a constructive generator for nested case-2 chain of depth m!
    def build_nested_case2(m: int):
        # Each stage k (0..m-1) has direction up if k%2==0 else down.
        # Maintain an active window (L, H) with L < H.
        # For up stage k: starts at cur (near L), goes up-down-up:
        #   cur -> p1 -> p2 -> tip_k (near H)
        #   feature is [p2, p1]. Wait: for k=0 we can pick [L, L+1] etc.
        #   For k >= 1 (coming from prev down stage's tip_{k-1} = L_prev, prev feature [prev_lo, prev_hi]):
        #   f_k = cur -> p1 MUST have gap with prev feature [prev_lo, prev_hi]:
        #     if up: p1 < prev_lo!
        #     if down: p1 > prev_hi!
        #   AND tip_k MUST NOT revoke ANY previous tip!
        #     All previous up tips >= tip_k (if up), all previous down tips <= tip_k (if down).
        #   WAIT A SECOND! Look at the constraint:
        #     Stage 0 (up): feature [10, 20], tip0 = 100.
        #     Stage 1 (down): f1 = 100 -> 80 (gap: 80 > 20!), s1 = 80 -> 90, t1 = 90 -> 30 (tip1 = 30).
        #       Check stage 0's second feature seq (up pens): [80, 90]. (only 1 pen!)
        #       Stage 1's feature seq (up pens): [80, 90]. leftTip = 80 > 30!
        #     Stage 2 (up): f2 = 30 -> 50 (gap with [80, 90]: 50 < 80!), s2 = 50 -> 40, t2 = 40 -> 70 (tip2 = 70 < 100!).
        #       Check stage 0's second feature seq (up pens): [80, 90], [30, 50], [40, 70] ->
        #       WAIT A MINUTE!!
        #       [80, 90], [30, 50], [40, 70] IS A BOTTOM FRACTAL!!
        #       [30, 50] strictDown from [80, 90] AND strictUp to [40, 70]!!
        #       SO STAGE 0 IMMEDIATELY CONFIRMS AT t2!!
        pass

    # WHOA!! CHECK THAT! Let's run a search for depth >= 2 on small grids!
    for max_p in [3, 4, 5, 6, 7, 8]:
        best_d = 0
        best_v = None
        best_path = None
        # Random + targeted search for lengths 6..18
        rng = random.Random(100 + max_p)
        for _ in range(15000):
            L = rng.randint(6, 16)
            verts = [rng.randint(0, max_p)]
            up = True
            ok = True
            for _i in range(L):
                if up:
                    if verts[-1] >= max_p: ok = False; break
                    verts.append(rng.randint(verts[-1] + 1, max_p))
                else:
                    if verts[-1] <= 0: ok = False; break
                    verts.append(rng.randint(0, verts[-1] - 1))
                up = not up
            if not ok: continue
            pens = pens_from_vertices(verts)
            d, path = check_chain_max_depth(pens, require_3_after_last=False)
            if d > best_d:
                best_d = d
                best_v = verts
                best_path = path
        print(f"  grid 0..{max_p}: max_nested_case2_depth={best_d}, path={best_path}, verts={best_v}")

    # WAIT! What if we allow same-direction (NOT alternating) pending case-2 candidates inside ONE segment?!
    # i.e. In a single upward segment, multiple candidate turning points i_1 < i_2 < ... < i_m all enter case-2
    # and all stay pending simultaneously?
    # Let's check THAT too!
    print("\n--- Checking same-segment simultaneous pending case-2 candidates ---")
    for max_p in [3, 4, 5, 6, 7]:
        best_cnt = 0
        best_info = None
        rng = random.Random(200 + max_p)
        for _ in range(15000):
            L = rng.randint(6, 18)
            verts = [rng.randint(0, max_p)]
            up = True
            ok = True
            for _i in range(L):
                if up:
                    if verts[-1] >= max_p: ok = False; break
                    verts.append(rng.randint(verts[-1] + 1, max_p))
                else:
                    if verts[-1] <= 0: ok = False; break
                    verts.append(rng.randint(0, verts[-1] - 1))
                up = not up
            if not ok: continue
            pens = pens_from_vertices(verts)
            # Count how many odd n in 3..L-3 are simultaneously pending case-2 for segment starting at 0
            cands = []
            for n in range(3, L - 2, 2):
                chunk = pens[:n]
                after = pens[n:]
                if not valid_seg_chunk(chunk): continue
                std = std_feature_seq('up', feature_seq('up', chunk))
                if not std: continue
                l = std[-1]
                f = after[0]
                if not overlaps_list(f.range, [after[1].range, after[2].range]): continue
                tip = f.start_val
                if not advances('up', l.hi, tip): continue
                if not has_feature_gap(l, f.range): continue
                if any(advances('up', tip, p.stop_val) for p in after[1:]): continue
                if observe_break_main('up', 'secondFractal', tip, f.stop_val, [f.range], [], False, False, after[1:]) is not None:
                    continue
                cands.append((n, tip))
            if len(cands) > best_cnt:
                best_cnt = len(cands)
                best_info = (cands, verts)
        print(f"  grid 0..{max_p}: max_simultaneous_pending_same_seg={best_cnt}, info={best_info}")

if __name__ == "__main__":
    exp_5b_destroyed_by_segment()
    exp_4a_different_starts()
    exp_3_pending_case2_chains()
