#!/usr/bin/env python3
"""
FM-22 精细边界验证脚本：
1. 标准上涨折线 C1 下：全部 8 组 CarryNineParams、zone vs zZone、carryClass 精确输出
2. 在线 T 档与离线 T 档完整公式对比（任意非交替非共端段列，包含 seed>0）
3. 默认规则 carryClass = some 1 的精确二分（途径一 vs 途径二）
4. 寻找尽量小、简洁的见证：
   - 第 2 项：默认档 tight=9、requireEntry 档 tight=10、总块长 > 9（前导段 / 途径二）
   - 第 3 项：在线 T 档 vs 离线 T 档 hasExp 分离最小见证；非交替 F 档 vs T 档分离最小见证
   - 第 4 项：途径二成立的具体小见证（展示前枢、第三类事件、后枢、zZone 扩展）
   - 第 5 项：标准上涨折线 10->6->9->7->20->16->19->17
   - 第 7 项：默认档同时存在 score=2 与 score=1 的多升级候选见证（展示优先机制打破多候选）
"""
from itertools import product
import random
from explore_fm22 import (
    Seg, Params, DEFAULT_PARAMS, ALL_PARAMS,
    poly, window_opt, ext_run, rel_pos, expands_with,
    first_break_or_expand, first_online_break_or_expand,
    early_timing_pullback, carry_class, carry_score, carry_ends,
    carry_seed, carry_start, nine_at, block_ext_within,
    has_expansion_after, rand_general_segs
)

def main():
    print("=== 1. 标准上涨折线 C1 在全部 8 组参数与 zone/zZone 下的检验 ===")
    c1_count = 0
    zone_not_exp = 0
    zzone_not_sep = 0
    cls1_by_param = {p: 0 for p in ALL_PARAMS}
    default_class_mismatch = 0
    for p0, p1, p2, p3, p4, p5, p6, p7 in product(range(8), repeat=8):
        if not (p1 < p0 and p1 < p2 and p3 < p2 and p3 < p4 and p5 < p4 and p5 < p6 and p7 < p6):
            continue
        if not (p3 <= p0 and p7 <= p4):
            continue
        if not (max(p0, p2) < min(p5, p7)):
            continue
        c1_count += 1
        xs = poly([p0, p1, p2, p3, p4, p5, p6, p7])
        z1 = window_opt(xs, 0, 4)
        z2 = window_opt(xs, 4, 7)
        if rel_pos(z1.zone, z2.zone) != "expansionUp":
            zone_not_exp += 1
        if rel_pos(z1.zZone, z2.zZone) != "separatedUp":
            zzone_not_sep += 1
        for p in ALL_PARAMS:
            for j in range(10):
                if carry_class(p, xs, 0, j) == 1:
                    cls1_by_param[p] += 1
        for j in range(10):
            got = carry_class(DEFAULT_PARAMS, xs, 0, j)
            want = 0 if j == 4 else None
            if got != want:
                default_class_mismatch += 1
    print(f"  C1 总数={c1_count}, zone!=expansionUp={zone_not_exp}, zZone!=separatedUp={zzone_not_sep}")
    print(f"  default carryClass != (if j=4 then 0 else none): {default_class_mismatch}")
    print(f"  各参数 carryClass=1 计数: {cls1_by_param}")

    print("\n=== 2. 在线 T 档完整公式检验 (30,000 条随机一般段列) ===")
    rng = random.Random(42)
    on_mismatch = 0
    on_hits = 0
    for _ in range(30000):
        L = rng.randint(0, 12)
        xs = rand_general_segs(rng, L, max_v=4)
        seed = rng.randint(0, max(0, L - 1)) if L > 0 else 0
        got = first_online_break_or_expand(xs, seed, True)
        z = window_opt(xs, seed, seed + ext_run(xs, seed))
        want = None
        if z is not None:
            dep = z.departure_index("up", xs)
            if dep is None:
                dep = z.departure_index("down", xs)
            if dep is not None:
                want = (z.stop, False)
        if got != want:
            on_mismatch += 1
            print(f"  [ONLINE T MISMATCH] seed={seed} xs={xs} got={got} want={want}")
        if got is not None:
            on_hits += 1
    print(f"  在线 T 档 30,000 次: 失配={on_mismatch}, 命中={on_hits}")

    print("\n=== 3. 默认规则 carryClass=some 1 二分检验 (30,000 次) ===")
    split_hits = 0
    split_fails = 0
    via_nine = 0
    via_pb = 0
    both = 0
    for _ in range(30000):
        L = rng.randint(3, 14)
        xs = rand_general_segs(rng, L, max_v=4)
        i = rng.randint(0, max(0, L - 3))
        for j in range(i + 3, L + 1):
            if carry_class(DEFAULT_PARAMS, xs, i, j) == 1:
                split_hits += 1
                seed = carry_seed(DEFAULT_PARAMS, xs, carry_start(DEFAULT_PARAMS, i))
                is_nine = (j == seed + 9 and window_opt(xs, seed, seed + 9) is not None and nine_at(xs, seed))
                is_pb = (not (seed + 9 <= j and window_opt(xs, seed, seed + 9) is not None)) and early_timing_pullback(xs, seed, j) and block_ext_within(9, xs[i:j])
                if is_nine:
                    via_nine += 1
                if is_pb:
                    via_pb += 1
                if is_nine and is_pb:
                    both += 1
                if not (is_nine or is_pb):
                    split_fails += 1
    print(f"  命中={split_hits}, 途径一={via_nine}, 途径二={via_pb}, 重叠={both}, 违例={split_fails}")

    print("\n=== 4. 寻找精简见证 ===")
    # 4a. 途径二最简交替共端折线（价位 0..5，7 段）
    pb_witness = None
    for ps in product(range(5), repeat=8):
        if any(a == b for a, b in zip(ps, ps[1:])):
            continue
        xs = poly(ps)
        if not all(a.dir != b.dir for a, b in zip(xs, xs[1:])):
            continue
        if early_timing_pullback(xs, 0, 7) and carry_class(DEFAULT_PARAMS, xs, 0, 7) == 1:
            pb_witness = ps
            break
    print(f"  途径二最简 7 段严格交替折线: {pb_witness}")
    if pb_witness:
        xs = poly(pb_witness)
        print(f"    carry_ends={carry_ends(DEFAULT_PARAMS, xs, 0)}, z1={window_opt(xs,0,4).zZone if window_opt(xs,0,4) else None}, z2={window_opt(xs,4,7).zZone if window_opt(xs,4,7) else None}")

    # 4b. 在线 vs 离线 T 档 hasExp 分离的严格交替折线（7 段）
    online_sep_alt = None
    for ps in product(range(5), repeat=8):
        if any(a == b for a, b in zip(ps, ps[1:])):
            continue
        xs = poly(ps)
        if not all(a.dir != b.dir for a, b in zip(xs, xs[1:])):
            continue
        off = first_break_or_expand(xs, 0, True)
        onl = first_online_break_or_expand(xs, 0, True)
        if off is not None and onl is not None and off != onl:
            online_sep_alt = (ps, off, onl)
            break
    print(f"  在线 vs 离线 T 档 hasExp 分离最简严格交替折线: {online_sep_alt}")

    # 4c. 默认档总块长 > 9 的最简严格交替折线（通过前导段：10 段，1 段前导 + 9 段同核）
    # 如 10->20->1->2->1->2->1->2->1->2->1 (首段 [10,20] 与后面 [1,2] 不交，seed=1，j=10)
    lead10 = poly([10, 20, 0, 1, 0, 1, 0, 1, 0, 1, 0])
    print(f"  前导+九段总块长10例: len={len(lead10)}, alt={all(a.dir!=b.dir for a,b in zip(lead10,lead10[1:]))}, ends={carry_ends(DEFAULT_PARAMS, lead10, 0)}, blockExtWithin(9)={block_ext_within(9, lead10)}")

    # 4d. 默认档同时存在 score=2 与 score=1 候选的尽量短严格交替折线
    multi_alt = None
    for L in (8, 9, 10):
        for _ in range(20000):
            ps = [rng.randint(0, 5)]
            d = 1
            for _ in range(L):
                cands = [v for v in range(6) if (v > ps[-1] if d == 1 else v < ps[-1])]
                if not cands:
                    break
                ps.append(rng.choice(cands))
                d = -d
            if len(ps) != L + 1:
                continue
            xs = poly(ps)
            ends = carry_ends(DEFAULT_PARAMS, xs, 0)
            scs = [sc for _, sc in ends]
            if 2 in scs and 1 in scs:
                multi_alt = (ps, ends)
                break
        if multi_alt:
            break
    print(f"  默认档多升级候选 (score=2 与 score=1 共存) 严格交替折线: {multi_alt}")

if __name__ == "__main__":
    main()
