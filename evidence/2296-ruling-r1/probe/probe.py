# 非规范探针：把 C 包 Center/CarryNine 的相关定义逐句转写成 Python，只用来核对手算。
# 不是 Lean 求值，不能当作行为见证；正式见证以 Mac 上真实 Lean 定义为准。
UP, DOWN = 'up', 'down'
def flip(d): return DOWN if d == UP else UP
def zig(points):
    out = []
    for a, b in zip(points, points[1:]):
        out.append((UP if b > a else DOWN, min(a, b), max(a, b)))
    return out
def overlaps(a, b): return max(a[0], b[0]) <= min(a[1], b[1])
def seed_bounds(a, b, c): return (max(a[1], b[1], c[1]), min(a[2], b[2], c[2]))
def window(xs, i, j):
    if j > len(xs): return None
    ext = xs[i:j]
    if len(ext) < 3: return None
    lo, hi = seed_bounds(*ext[:3])
    if lo > hi: return None
    if not all(overlaps((lo, hi), (s[1], s[2])) for s in ext[3:]): return None
    return {'start': i, 'cover': ext, 'core': (lo, hi), 'stop': i + len(ext)}
def cover_hull(z):
    lo, hi = z['core']
    for s in z['cover']: lo, hi = min(lo, s[1]), max(hi, s[2])
    return (lo, hi)
def z_hull(z):
    zs = [s for s in z['cover'] if s[0] == z['cover'][0][0]]
    return (min(s[1] for s in zs), max(s[2] for s in zs))
def rel_pos(ac, ah, bc, bh):
    if ah[1] < bh[0]: return 'separatedUp'
    if bh[1] < ah[0]: return 'separatedDown'
    if ac[1] < bc[0]: return 'expansionUp'
    if bc[1] < ac[0]: return 'expansionDown'
    return 'coresOverlap'
def extends_with(z, s): return overlaps(z['core'], (s[1], s[2]))
def leaves_up(z, s): return z['core'][1] < s[1]
def leaves_down(z, s): return s[2] < z['core'][0]
def third_buy_event(z, leave, back): return z['core'][1] < leave[2] and back[0] == DOWN and leaves_up(z, back)
def third_sell_event(z, leave, back): return leave[1] < z['core'][0] and back[0] == UP and leaves_down(z, back)
def third_shape_at(z, d, xs, k):
    if xs[z['start']:z['stop']] != z['cover']: return False
    if k + 1 >= len(xs): return False
    leave, back = xs[k], xs[k + 1]
    if d == UP:
        return (k + 1 == z['stop'] or (k == z['stop'] and leaves_up(z, leave))) and third_buy_event(z, leave, back)
    return (k + 1 == z['stop'] or (k == z['stop'] and leaves_down(z, leave))) and third_sell_event(z, leave, back)
def third_at(z, d, xs, k, new):
    return (not new or z['start'] + 3 <= k) and third_shape_at(z, d, xs, k)
def departure_index(z, d, xs, new):
    for k in (z['stop'] - 1, z['stop']):
        if third_at(z, d, xs, k, new): return k
    return None
def ext_run(xs, start):
    t = xs[start:]
    if len(t) < 3: return 0
    lo, hi = seed_bounds(*t[:3])
    if lo > hi: return 0
    n = 3
    for s in t[3:]:
        if overlaps((lo, hi), (s[1], s[2])): n += 1
        else: break
    return n
def first_seed_from(xs, start):
    for n in range(start, len(xs)):
        if window(xs, n, n + 3): return n
    return None
def expands_with(z, nxt, new):
    h = z_hull if new else cover_hull
    return rel_pos(z['core'], h(z), nxt['core'], h(nxt)) in ('expansionUp', 'expansionDown')
def has_expansion_after(xs, z, k, new):
    n = first_seed_from(xs, k + 1)
    if n is None: return False
    return any((w := window(xs, n, n + 3 + e)) is not None and expands_with(z, w, new) for e in range(max(ext_run(xs, n) - 2, 0)))
def first_break_or_expand(xs, seed, require_third, new):
    z = window(xs, seed, seed + ext_run(xs, seed))
    if z is None or z['stop'] >= len(xs): return None
    if extends_with(z, xs[z['stop']]): return None
    for k in range(z['stop'] - 1, len(xs)):
        if k + 1 >= len(xs): continue
        leave, back = xs[k], xs[k + 1]
        if flip(back[0]) == UP:
            crosses, gap, third = z['core'][1] < leave[2], leaves_up(z, leave), third_buy_event(z, leave, back)
        else:
            crosses, gap, third = leave[1] < z['core'][0], leaves_down(z, leave), third_sell_event(z, leave, back)
        if new:
            first_pair = extends_with(z, leave) or (gap and k >= 1 and extends_with(z, xs[k - 1]))
            third = third and z['start'] + 3 <= k and first_pair
        cut_end = k if gap else k + 1
        exp = has_expansion_after(xs, z, k, new)
        if third: return (cut_end, exp)
        if not require_third and crosses and exp: return (cut_end, True)
    return None
def early_timing_pullback(xs, seed, j, new):
    xs = xs[:j]
    for extra in range(7):
        z = window(xs, seed, seed + 3 + extra)
        if z is None: continue
        k = departure_index(z, UP, xs, new)
        if k is None: k = departure_index(z, DOWN, xs, new)
        if k is None: continue
        n = first_seed_from(xs, k + 1)
        if n is None: continue
        nxt = window(xs, n, j)
        if nxt is not None and len(nxt['cover']) <= 9 and expands_with(z, nxt, new): return True
    return False
def carry_class_default(xs, i, j, new):
    seed = first_seed_from(xs, i)
    if seed is None or j > len(xs) or j < seed + 3: return None
    cap = seed + 9
    if cap <= j and window(xs, seed, cap): return 'cap-branch'
    blk = xs[i:j]
    if early_timing_pullback(xs, seed, j, new) and all(ext_run(blk, s) <= 9 for s in range(len(blk))): return 1
    if cap <= j: return None
    z = window(xs, seed, j)
    if z is not None and j < len(xs): return 0 if not extends_with(z, xs[j]) else None
    return None
def show(title, fn):
    print(f'{title}: 旧={fn(False)!r} 新={fn(True)!r}')
print('== P0-3')
a = zig([0, 1, 0, 3, 2]); za = window(a, 0, 3)
show('四段 0-1-0-3-2 thirdAt up k=2', lambda n: third_at(za, UP, a, 2, n))
show('四段 departureIndex up', lambda n: departure_index(za, UP, a, n))
am = zig([3, 2, 3, 0, 1]); zam = window(am, 0, 3)
show('四段镜像 3-2-3-0-1 thirdAt down k=2', lambda n: third_at(zam, DOWN, am, 2, n))
b = zig([2, 0, 1, 0, 3, 2]); zb = window(b, 0, 4); zb1 = window(b, 1, 4)
show('五段 2-0-1-0-3-2 thirdAt up k=3（枢起于 0）', lambda n: third_at(zb, UP, b, 3, n))
show('五段内嵌四段（枢起于 1）thirdAt up k=3', lambda n: third_at(zb1, UP, b, 3, n))
bm = zig([1, 3, 2, 3, 0, 1]); zbm = window(bm, 0, 4)
show('五段镜像 1-3-2-3-0-1 thirdAt down k=3', lambda n: third_at(zbm, DOWN, bm, 3, n))
c = zig([0, 1, 0, 3, 2, 5, 4])
show('回填检验 0-1-0-3-2-5-4 扫描器 requireThird=true', lambda n: first_break_or_expand(c, 0, True, n))
show('回填检验 同上 requireThird=false', lambda n: first_break_or_expand(c, 0, False, n))
g = [(UP, 0, 1), (DOWN, 0, 1), (UP, 0, 1), (UP, 2, 3), (DOWN, 2, 3)]; zg = window(g, 0, 3)
show('跳空离开五段 thirdAt up k=3', lambda n: third_at(zg, UP, g, 3, n))
print('== P0-4')
p = [(DOWN, 0, 1), (UP, 0, 2), (DOWN, 0, 1), (UP, 0, 3), (DOWN, 2, 3), (UP, 2, 3), (DOWN, 2, 3)]
z1, z2 = window(p, 0, 3), window(p, 4, 7)
print('简报反例 全覆盖外缘', cover_hull(z1), cover_hull(z2), rel_pos(z1['core'], cover_hull(z1), z2['core'], cover_hull(z2)))
print('简报反例 Z 段外缘', z_hull(z1), z_hull(z2), rel_pos(z1['core'], z_hull(z1), z2['core'], z_hull(z2)))
t = zig([10, 6, 9, 7, 20, 16, 19, 17]); ta, tb = window(t, 0, 4), window(t, 4, 7)
print('标准上涨折线 核', ta['core'], tb['core'], '全覆盖外缘', cover_hull(ta), cover_hull(tb), 'Z 段外缘', z_hull(ta), z_hull(tb))
show('标准上涨折线 expandsWith', lambda n: expands_with(ta, tb, n))
show('标准上涨折线 earlyTimingPullback seed=0 j=7', lambda n: early_timing_pullback(t, 0, 7, n))
show('标准上涨折线 carryClass default i=0 j=7', lambda n: carry_class_default(t, 0, 7, n))
show('标准上涨折线 carryClass default i=0 j=4', lambda n: carry_class_default(t, 0, 4, n))
e = zig([10, 6, 9, 7, 14, 10, 13, 11]); ea, eb = window(e, 0, 4), window(e, 4, 7)
print('真扩展折线 核', ea['core'], eb['core'], 'Z 段外缘', z_hull(ea), z_hull(eb))
show('真扩展折线 expandsWith', lambda n: expands_with(ea, eb, n))
show('真扩展折线 carryClass default i=0 j=7', lambda n: carry_class_default(e, 0, 7, n))
