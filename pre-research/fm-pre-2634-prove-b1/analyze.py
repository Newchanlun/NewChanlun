import json
import re
from pathlib import Path
from itertools import product

base = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-prove-b1/input")
basis = [json.loads(line) for line in (base / "basis.txt").read_text().splitlines() if line.strip()]
print(f"Total basis entries: {len(basis)}")

# 1. Exact shift-duplicate detection
# Normalize a literal like "Seed+1" or "!GapDown2+3" into (neg, name, shift)
def parse_lit(lit):
    neg = lit.startswith("!")
    body = lit[1:] if neg else lit
    name, off = body.rsplit("+", 1)
    return (neg, name, int(off))

def shift_entry(entry):
    lits = [parse_lit(p) for p in entry["premises"]] + [parse_lit(entry["conclusion"])]
    min_off = min(off for _, _, off in lits)
    norm_prem = tuple(sorted((neg, name, off - min_off) for neg, name, off in [parse_lit(p) for p in entry["premises"]]))
    c_neg, c_name, c_off = parse_lit(entry["conclusion"])
    norm_conc = (c_neg, c_name, c_off - min_off)
    span_lo, span_hi = entry["span"]
    norm_span = (span_lo - min_off, span_hi - min_off)
    return min_off, (entry["kind"], norm_prem, norm_conc, norm_span)

groups = {}
for e in basis:
    min_off, key = shift_entry(e)
    groups.setdefault(key, []).append((min_off, e))

kept = []
dropped = []
for key, items in groups.items():
    items.sort(key=lambda x: x[0])
    kept.append(items[0][1])
    for off, e in items[1:]:
        dropped.append((e["id"], items[0][1]["id"], off - items[0][0]))

print(f"Kept after exact shift dedup: {len(kept)}, Dropped: {len(dropped)}")
for d_id, k_id, delta in dropped:
    print(f"  DROP {d_id}  (shift +{delta} of {k_id})")

# Check if there are also equivalences with !SeparatedDown+0 <-> !GapDown1+k etc.
print("\nAll equivalences kept:")
for e in kept:
    if e["kind"] == "equivalence":
        print(f"  {e['id']}: {e['premises']} <-> {e['conclusion']} (span {e['span']}, backed={e['backed']}, support={e['support']})")

# 2. Check all 87 candidates on weak zigzags (allowing lo == hi, i.e. flat segments!)
# For a window of length W (at most 7), we need W+1 points p[0..W] in {0, ..., W}.
# Even better: test all weak zigzags with values in 0..k for small k, AND random/exhaustive weak zigzags!
# Wait: for W=3 (4 pts, vals 0..3): <= 4^4 = 256.
# For W=4 (5 pts, vals 0..4): <= 5^5 = 3125.
# For W=5 (6 pts, vals 0..5): <= 6^6 = 46656.
# For W=6 (7 pts, vals 0..5): let's check all weak zigzags up to length 7 with 0..4 or 0..5 (pruned by zigzag monotonicity!).

def make_segs(pts, first_up):
    # returns list of (dir_up, lo, hi)
    segs = []
    up = first_up
    for k in range(len(pts) - 1):
        a, b = pts[k], pts[k+1]
        if up:
            segs.append((True, a, b))
        else:
            segs.append((False, b, a))
        up = not up
    return segs

def overlaps(a, b):
    return max(a[1], b[1]) <= min(a[2], b[2])

def gap_up(a, b):
    return a[2] < b[1]

def gap_down(a, b):
    return b[2] < a[1]

def contains(a, b):
    return a[1] <= b[1] and b[2] <= a[2]

def seed_bounds(a, b, c):
    return (max(a[1], b[1], c[1]), min(a[2], b[2], c[2]))

def can_seed(segs, i):
    if i + 3 > len(segs):
        return False
    lo, hi = seed_bounds(segs[i], segs[i+1], segs[i+2])
    return lo <= hi

def window3_core_hull(segs, i):
    if not can_seed(segs, i):
        return None
    a, b, c = segs[i], segs[i+1], segs[i+2]
    clo, chi = seed_bounds(a, b, c)
    # zSegs for 3 alternating segments: a and c have same dir as a, b has opposite dir
    # zZone hull starts from core and folds over zSegs = [a, c]
    hlo = min(clo, a[1], c[1])
    hhi = max(chi, a[2], c[2])
    return (clo, chi, hlo, hhi)

def ext_run(segs, i):
    if not can_seed(segs, i):
        return 0
    clo, chi = seed_bounds(segs[i], segs[i+1], segs[i+2])
    cnt = 3
    for s in segs[i+3:]:
        if max(clo, s[1]) <= min(chi, s[2]):
            cnt += 1
        else:
            break
    return cnt

def rel_pos(ch1, ch2):
    c1l, c1h, h1l, h1h = ch1
    c2l, c2h, h2l, h2h = ch2
    if h1h < h2l: return "separatedUp"
    if h2h < h1l: return "separatedDown"
    if c1h < c2l: return "expansionUp"
    if c2h < c1l: return "expansionDown"
    return "coresOverlap"

def eval_atom(segs, name, off):
    if name in ("Seed", "Window3", "Triple"):
        return can_seed(segs, off)
    if name == "EndOverlap":
        return overlaps(segs[off], segs[off+2])
    if name == "ExtRunGe3": return ext_run(segs, off) >= 3
    if name == "ExtRunGe4": return ext_run(segs, off) >= 4
    if name == "ExtRunGe5": return ext_run(segs, off) >= 5
    if name == "ExtRunGe6": return ext_run(segs, off) >= 6
    if name == "ExtRunGe7": return ext_run(segs, off) >= 7
    if name == "ExtendsWith":
        ch = window3_core_hull(segs, off)
        if ch is None: return False
        s = segs[off+3]
        return max(ch[0], s[1]) <= min(ch[1], s[2])
    if name == "LeavesUp":
        ch = window3_core_hull(segs, off)
        if ch is None: return False
        return ch[1] < segs[off+3][1]
    if name == "LeavesDown":
        ch = window3_core_hull(segs, off)
        if ch is None: return False
        return segs[off+3][2] < ch[0]
    if name == "GapUp1": return gap_up(segs[off], segs[off+1])
    if name == "GapDown1": return gap_down(segs[off], segs[off+1])
    if name == "GapUp2": return gap_up(segs[off], segs[off+2])
    if name == "GapDown2": return gap_down(segs[off], segs[off+2])
    if name == "Contains1": return contains(segs[off], segs[off+1])
    if name == "Contains2": return contains(segs[off], segs[off+2])
    if name == "Up": return segs[off][0]
    if name in ("CoresOverlap", "ExpansionUp", "ExpansionDown", "SeparatedUp", "SeparatedDown"):
        ch1 = window3_core_hull(segs, off)
        ch2 = window3_core_hull(segs, off+3)
        if ch1 is None or ch2 is None: return False
        rp = rel_pos(ch1, ch2)
        return rp.lower() == name.lower()
    raise ValueError(f"Unknown atom {name}")

def eval_lit(segs, lit):
    neg, name, off = parse_lit(lit)
    v = eval_atom(segs, name, off)
    return (not v) if neg else v

def eval_entry(segs, entry):
    ps = [eval_lit(segs, p) for p in entry["premises"]]
    c = eval_lit(segs, entry["conclusion"])
    if entry["kind"] == "equivalence":
        assert len(ps) == 1
        return ps[0] == c
    else:
        return (not all(ps)) or c

def gen_weak_zigzags(num_segs, max_val, first_up):
    # pts has length num_segs + 1
    def dfs(k, prev, up, acc):
        if k == num_segs:
            yield tuple(acc)
            return
        if up:
            for nxt in range(prev, max_val + 1):
                acc.append(nxt)
                yield from dfs(k + 1, nxt, False, acc)
                acc.pop()
        else:
            for nxt in range(0, prev + 1):
                acc.append(nxt)
                yield from dfs(k + 1, nxt, True, acc)
                acc.pop()
    for p0 in range(max_val + 1):
        yield from dfs(0, p0, first_up, [p0])

# Group kept entries by window length span[1]
by_len = {}
for e in kept:
    by_len.setdefault(e["span"][1], []).append(e)

refuted = {}
for wlen, entries in sorted(by_len.items()):
    # max_val = wlen is enough for ALL order types of wlen+1 points,
    # wait: for wlen=7, max_val=7 is a bit large? Let's test max_val=min(wlen, 4) first, then 5, 6!
    mv = min(wlen, 4)
    count = 0
    for first_up in (True, False):
        for pts in gen_weak_zigzags(wlen, mv, first_up):
            count += 1
            segs = make_segs(pts, first_up)
            for e in entries:
                if e["id"] in refuted:
                    continue
                if not eval_entry(segs, e):
                    refuted[e["id"]] = (first_up, pts)
    print(f"wlen={wlen} (max_val={mv}): tested {count} weak zigzags, refuted so far: {len(refuted)}")

if refuted:
    print("\n!!! REFUTED BY WEAK ZIGZAGS (FLAT SEGMENTS) !!!")
    for eid, (fu, pts) in refuted.items():
        print(f"  {eid}: first_up={fu}, pts={pts}")
else:
    print("\nNo counterexamples found with max_val<=4! Testing deeper...")
