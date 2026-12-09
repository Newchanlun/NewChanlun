#!/usr/bin/env python3
"""
补充独立核验脚本：
1. R2t（仅趋势完成块，同段表任取合法分解）是否有反例；
2. R2 + thirdShapeAt（去掉时序门与 cut-2 震荡门）是否有反例；
3. carryNineRule.default 在 R2 下是否有反例；
4. 诚实严格交替折线扩大到段数 7 的 R1 / R2 穷举，及一般非交替折线（段数 3..5）R1 / R2 穷举；
5. strongest_thirdPoint_on_extended_view 在完全随机合法 Seg（含字段乱填）下的反例搜寻与前提紧性检查。
"""

import itertools
import random
import time
import sys
sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/scripts")
from verify_fm25 import (
    Bar, Seg, Center, Finished, Decomposition,
    overlaps, gap_up, gap_down, ahead, edge, flip, leg, legs,
    center_window, can_seed_center, check_finished, classify_trend,
    phase_at, first_point, third_geometry, third_point, second_strength, oscillation_point,
    any_four_signal, const_true_judge, make_decomp, make_honest_closing,
    all_center_chains, carry_class_default, first_seed_from, ext_run
)

def has_r2_signal_with_shape(xs, cut):
    """检查同段表是否存在任意合法中心链与任意 origin，使 cut 处满足四谓词或无时序门的 thirdShapeAt。"""
    n = len(xs)
    chains = all_center_chains(xs, 0, n, max_c=2)
    for ch in chains:
        for o in range(cut + 1):
            d = make_decomp(xs, [0], [], ch, origin=o)
            if any_four_signal(d, const_true_judge, cut):
                return True
            if cut >= 2:
                z = d.recent(o, cut)
                if z is not None:
                    if z.third_shape_at("up", xs, cut - 2) or z.third_shape_at("down", xs, cut - 2):
                        return True
    return False

def test_r2_with_shape():
    print("=== 1. Test R2 even if thirdShapeAt (without timing/phase gates) is added ===")
    # 思路：寻找一段表和完成块 [0, stop)，使末段收在所有可能中枢核的严格内部！
    # 例：5 段 [10, 20, 12, 18, 13, 15] 或 4 段 [10, 20, 12, 18, 15]
    # 试 [10, 20, 12, 18, 15]:
    # s0=[10,20]↑, s1=[20,12]↓, s2=[12,18]↑, s3=[18,15]↓
    # 中心 [0,3): core=[12,18]; [0,4): core=[12,18] (s3=[15,18]触核); [1,4): core=[15,18] -> s3 exit=15 == core.lo! 哎呀 s3 刚好触 [1,4) 下沿！
    # 要让 s3=[18,15]↓ 在 [1,4) 里也不触下沿？[1,4) 的 core.lo = max(12, 12, 15) = 15，所以 4 段总被最后一段拉高 core.lo！
    # 试试 5 段，让末段 s4=[14, 16]↑ 被前面三段全包住！
    # s0=[10, 20]↑, s1=[20, 11]↓, s2=[11, 19]↑, s3=[19, 12]↓, s4=[12, 15]↑ -> [2,5) core=[12,15], s4.exit=15 == core.hi!
    # 啊！对于任何包含末段 s_{n-1} 的 3 段核 [n-3, n)，因为 core = [max lo, min hi]，
    # 若 s_{n-1} 向上且 exit = hi，则 core.hi = min(hi_{n-3}, hi_{n-2}, hi_{n-1}) <= hi_{n-1} = exit，
    # 所以在诚实折线上，只要 [n-3, n) 能成核，把中枢取为 [n-3, n) 就一定满足 oscPoint!
    # 哈哈！那只要让 [n-3, n) 不能成核，而 [0, n-1) 成核且 s_{n-1} 落在 [0, n-1) 核的严格内部即可！
    # wait: 如果 s_{n-1} 落在 [0, n-1) 核的严格内部，那它与 s_{n-2} 和 s_{n-3} 必重叠，所以 [n-3, n) 必然能成核！
    # WAIT A SECOND!! 真的吗？！检查一下数学定理！
    # 在任意段表 xs (长度 n >= 4) 上，设 z 覆盖 [0, n-1)，且 s_{n-1}.range 严格包含在 z.core 内：
    # 因为 z.core 与 s_{n-2}.range 重叠（s_{n-2} 延伸 z），s_{n-3}.range 与 z.core 重叠...
    # 它们三个和 z.core 都重叠，但 s_{n-3} 和 s_{n-2} 自身一定和 s_{n-1} 重叠吗？
    # 不一定！！z.core = [10, 20]，s_{n-3} = [5, 12]（只碰左半边 10..12），s_{n-2} = [18, 25]（只碰右半边 18..20），s_{n-1} = [14, 16]（在正中间）！
    # 等等，在共端折线上 s_{n-3}.exit = s_{n-2}.entry，如果 s_{n-3}=[5,12]↑，s_{n-2} 起点是 12 必须涵盖 12..25，那 [12,25] 与 [14,16] 重叠但与 [5,12] 只交于 12，不与 [14,16] 三者共交！
    # 于是 [n-3, n) 公共交为空，不能成核！
    # 试试构造！s0=[10,20]↑, s1=[20,10]↓, s2=[10,20]↑ (core=[10,20])
    # s3=[20,11]↓? 需要 s3 和 s4 不与 s5 共交：
    # s0=[10,20]↑, s1=[20,10]↓, s2=[10,20]↑ -> core=[10,20]
    # s3=[20,12]↓, s4=[12,18]↑, s5=[18,14]↓ -> [3,6) 交 [14,18] 非空。
    # 要让 s_{n-3}, s_{n-2}, s_{n-1} 公共交为空：在共端交替折线上，若 s_{n-3}=[a, b]↑, s_{n-2}=[b, c]↓, s_{n-1}=[c, d]↑，
    # 公共交是 [max(a, c), min(b, d)]！要它为空，只需 max(a, c) > min(b, d)，即 a > d 或 c > b。
    # c < b 恒成立（s_{n-2} 向下），所以只需 d < a！！
    # 也就是 s_{n-1} 整体低于 s_{n-3} 的起点 a！
    # 立即可构造！！
    # core = [0, 10]：s0=[0,10]↑, s1=[10,0]↓, s2=[0,10]↑ (core=[0,10])
    # s3=[10,8]↓? 不，要 s_{n-3} 向上 [a, b]=[6, 9]↑，s_{n-2}=[9, 1]↓，s_{n-1}=[1, 4]↑！
    # 这样 a=6 > 4=d，所以 s3,s4,s5 公共交为空！但 s5=[1,4]↑ 严格在 core=[0,10] 内部！！
    # 前面接 s0=[0,10]↑, s1=[10,0]↓, s2=[0,10]↑, s3=[10,6]↓, s4=[6,9]↑, s5=[9,1]↓, s6=[1,4]↑！
    # 查一下 [0,10,0,10,6,9,1,4] (7段)！！
    prices = [0, 10, 0, 10, 6, 9, 1, 4]
    xs = legs(prices)
    z0 = center_window(xs, 0, 7)
    print("Candidate 7-seg prices:", prices)
    print("  z0=[0,7):", z0.core if z0 else None)
    print("  all valid centers:", [(c.start, c.stop, c.core) for c in [center_window(xs, i, j) for i in range(7) for j in range(i+3, 8)] if c])
    print("  has_r2_signal_with_shape at cut=7:", has_r2_signal_with_shape(xs, 7))
    # 查每个包含或结束于 7 前的 center 在 cut=7 的表现
    for ch in all_center_chains(xs, 0, 7, max_c=2):
        for o in range(8):
            d = make_decomp(xs, [0], [], ch, origin=o)
            if any_four_signal(d, const_true_judge, 7):
                print("  HIT any_four:", [(c.start, c.stop, c.core) for c in ch], "origin=", o)
                break
    # 刚才 [1, 7) 也可能成核！因为 s1=[10,0]↓, s2=[0,10]↑, s3=[10,6]↓ => core=[6,10]；s5=[9,1]↓触核，但 s6=[1,4]↑ 不触 [6,10]！
    # 于是 [1, 6) 核 [6,10] 存在，段 5=[9,1]↓ 向下出核，段 6=[1,4]↑ 整体低于 6 => 三卖！哈哈，妙啊！
    # 那用搜索找有没有真正连 thirdShapeAt 也没有的诚实折线！
    found = None
    rng = random.Random(42)
    for n in range(4, 8):
        for _ in range(8000):
            p = [rng.randint(0, 6)]
            up = rng.choice([True, False])
            for _ in range(n):
                if up:
                    p.append(rng.randint(p[-1] + 1, p[-1] + 6))
                else:
                    p.append(rng.randint(p[-1] - 6, p[-1] - 1))
                up = not up
            xs2 = legs(p)
            # 找是否存在一个有分类完成块 [0, n)
            chs = all_center_chains(xs2, 0, n, max_c=2)
            has_blk = False
            for ch in chs:
                if ch and check_finished(xs2, 0, n, ch) and classify_trend(Finished(0, n, tuple(ch))) is not None:
                    has_blk = True
                    break
            if has_blk and not has_r2_signal_with_shape(xs2, n):
                found = (p, n)
                break
        if found:
            break
    print("Random search (honest alt len 4..7) for R2+thirdShapeAt counterexample:", found)

    # 也在一般合法 Seg（如高阶粗化段，exit 在 range 内部）上测 R2+thirdShapeAt
    # 极简 3 段：s0=s1=s2 都是 dir='up', range=[0,10], entry=5, exit=5！
    # 唯一合法中心 [0,3) core=[0,10]，cut=3 处 phase=oscillation，但 exit=5 严格在 (0, 10) 内部！
    s_in = Seg("up", Bar(0, 10), 5, 5)
    xs_in = [s_in, s_in, s_in]
    print("3-seg interior-exit general Seg [0..10, exit=5] has_r2_signal_with_shape at cut=3:",
          has_r2_signal_with_shape(xs_in, 3))

def test_r2_trend_only():
    print("\n=== 2. Test R2t (Trend completed blocks ONLY, arbitrary d' on same steps) ===")
    # 构造一个有合法趋势块 [0, 8) 的诚实严格交替折线，末段不触发任何信号
    # 思路：上涨趋势 z1=[0,3), 连接段 s3, z2=[4,7), 末段 s7 向下（或向上）收在 z2.core 内部，且 [5,8) 不可成核、无三类点？
    # 如果 s7 在 z2.core 内部，前两段 s5, s6 触核，那 [5,8) 在诚实折线上往往成核；
    # 除非像 [0,1,0,3,2] 那样，z2 是 [4,7)，s7 向上离开后 s8 回试不回核（形成第 8 段）：
    # [0, 1, 0, 1, 5, 6, 5, 8, 7] -> 8 段！
    # s0=[0,1]↑, s1=[1,0]↓, s2=[0,1]↑ (z1=[0,3) core=[0,1], zZone=[0,1])
    # s3=[1,5]↑ (连接段)
    # s4=[5,6]↑? 要严格交替：s2↑, s3↓ 不行。改下跌趋势：
    # s0=[10,11]↑, s1=[11,10]↓, s2=[10,11]↑ (z1=[0,3) core=[10,11], zZone=[10,11])
    # s3=[11,5]↓ (连接段)
    # s4=[5,6]↑, s5=[6,5]↓, s6=[5,8]↑, s7=[8,7]↓ (z2=[4,7) core=[5,6], zZone=[5,8] < 10!)
    # 查 [10, 11, 10, 11, 5, 6, 5, 8, 7] (8 段)！
    # Wait: z1=[0,3) zZone=[10,11], z2=[4,7) zZone=[5,8], gapDown([10,11], [5,8]) = True!!
    # b = Finished(0, 8, (z1, z2)) => classifyTrend = downtrend!!
    # 现在查切点 8 在任意合法分解 d' 下有没有信号！
    # 1. firstPoint at 8: s7=[8,7]↓, exit=7 > z2.core.lo=5，不满足 firstExit (7 < 5 假)！
    #    且任何其他两枢组合？[4,8) 含 s7=[7,8] 不触 [5,6]；[5,8) s5=[5,6], s6=[5,8], s7=[7,8] 交为空！
    #    [3,6) s3=[5,11], s4=[5,6], s5=[5,6] 核 [5,6]，s6=[5,8] 延伸，s7=[7,8] 不延伸 => z=[3,7) core=[5,6]！
    #    啊哈！z=[3,7) 的 z.start=3, 离开段 k=6=3+3 >= z.start+3，就会在切点 8 报三买！
    # 巧妙！为了不让 [3,6) 成核，让 s3 不与 s4,s5 重叠？共端的话 s3=[11,5]↓ 必含 5，而 s4=[5,6]↑, s5=[6,5]↓ 也含 5，所以 [3,6) 必交于单点 5！
    # 那就把 s4 往下拉一点再上来，或者让 z2 是下跌的：
    # s0=[20,21]↑, s1=[21,20]↓, s2=[20,21]↑ (z1=[0,3), zZone=[20,21])
    # s3=[21,15]↓ (连接段，到 15)
    # s4=[15,16]↑, s5=[16,13]↓, s6=[13,14]↑, s7=[14,10]↓, s8=[10,11]↑!!
    # 检查 s3=[15,21], s4=[15,16], s5=[13,16], s6=[13,14], s7=[10,14], s8=[10,11]：
    # [3,6): [15,21] ∩ [15,16] ∩ [13,16] = [15,16] -> 不含 s6=[13,14]！所以 [3,6) 止于 6，离开段 6 是向下？
    # 让 z2=[5,8) core=[13,14]：s5=[16,13]↓, s6=[13,14]↑, s7=[14,10]↓ (core=[13,14], zZone=[10,16] < 20!)
    # s8=[10,11]↑ (leavesDown core=[13,14])!
    # 看一下 [4,7): s4=[15,16], s5=[13,16], s6=[13,14] -> 交为空 (15 > 14)！
    # 看一下 [6,9): s6=[13,14], s7=[10,14], s8=[10,11] -> 交为空 (13 > 11)！
    # 哇！！[5,8) 是靠近末端的唯一中枢，而且 s7 (k=7) 是成核第三段，s8=[10,11]↑ 是回试段！
    # 查这个 9 段折线：[20, 21, 20, 21, 15, 16, 13, 14, 10, 11]！
    prices_t = [20, 21, 20, 21, 15, 16, 13, 14, 10, 11]
    xs_t = legs(prices_t)
    z1 = center_window(xs_t, 0, 3)
    z2 = center_window(xs_t, 5, 8)
    print("Candidate R2t prices:", prices_t)
    all_c = [center_window(xs_t, i, j) for i in range(len(xs_t)) for j in range(i+3, len(xs_t)+1)]
    all_c = [c for c in all_c if c is not None]
    print("  All valid centers:", [(c.start, c.stop, c.core) for c in all_c])
    ft = Finished(0, 9, (z1, z2))
    print("  check_finished(0, 9, [z1, z2]):", check_finished(xs_t, 0, 9, [z1, z2]))
    print("  classify_trend:", classify_trend(ft))
    # 注意 [3,6) 是可成核窗口，如果 [0,9) 只放 z1,z2，[3,6) 会被 accounted 查到！
    # 那把 s3, s4 改成 s3=[21,15]↓, s4=[15,14]? 不行，要交替。让 [3,6) 不成核很简单：
    # s3=[21,16]↓, s4=[16,17]↑, s5=[17,12]↓, s6=[12,14]↑, s7=[14,10]↓, s8=[10,11]↑ -> [3,6) 交 [16,17] 仍成核！
    # 要让 s3, s4, s5 不成核，只需 s5 不与 s3 交？不，s4 是短反弹 [16,17]，s5=[17,12] 必跨过 [16,17]！
    # 在共端交替折线上，只要 s4 被 s3 和 s5 跨过，s3,s4,s5 必交于 s4！要不成核，需 s5 的低点 > s3 的高点（向上趋势）或 s5 是短回抽不破 s3...不对，s3 向下，s5 也向下，所以 s3 和 s5 只要 s5 起点 < s3 终点？不可能，因为 s4 向上！
    # 等等！让 z1 覆盖 s3！即 z1=[0,4)，或者让 s3 是向上段？
    # s0=[21,20]↓, s1=[20,21]↑, s2=[21,20]↓ (z1=[0,3)) -> s3=[20,16]↓ 不交替。
    # s0=[20,21]↑, s1=[21,20]↓, s2=[20,21]↑, s3=[21,15]↓ (z1=[0,4), core=[20,21], zSegs(↑)={s0,s2}, zZone=[20,21]!)
    # s4=[15,16]↑, s5=[16,15]↓, s6=[15,18]↑, s7=[18,17]↓!!
    # CHECK THIS!! [20, 21, 20, 21, 15, 16, 15, 18, 17] (8 段！)：
    # z1=[0,4) core=[20,21], zZone=[20,21]; z2=[4,7) core=[15,16], zZone=[15,18] < 20!
    # 唯一的问题是 s3=[21,15]↓, s4=[15,16]↑, s5=[16,15]↓ 构成 [3,6)！如果另一个账本 d' 取 [3,7) 就会在切点 8 报三买！
    # 只要让 s3=[21,18]↓? 不行。把 z2 下移，不让 s3 与 s5 交：用两段连接段！s3=[21,19]↓, s4=[19,20]↑(触 z1=[20,21]!), s5=[20,14]↓(不与 s6,s7 交? 仍交于 14!)
    # 啊！如果 s_{k-1} 向下到 14，s_k 向上到 15，s_{k+1} 向下到 13，它们三个总交于 14！
    # 唯一让 [3,6) 不在切点 8 报三买/震荡的方法：让 z2 向下离开时 [3,6) 的核跟 s7 不满足三买！
    # 试试在 [20, 21, 20, 21, 15, 16, 15, 18, 17] 里把 z2 的离开改向下！
    # s0=[20,21]↑, s1=[21,20]↓, s2=[20,21]↑ (z1=[0,3), core=[20,21], zZone=[20,21])
    # s3=[21,15]↓ (段3), s4=[15,16]↑ (段4), s5=[16,13]↓ (段5), s6=[13,14]↑ (段6), s7=[14,10]↓ (段7), s8=[10,11]↑ (段8)
    # 前面 z1=[0,4) 覆盖段 3，则 [3,6) 与 z1 重叠，所以 [0,9) 用 z1=[0,4), z2=[5,8) 过了 accounted!!
    # 哦等下：段 4=[15,16]↑, 段 5=[16,13]↓, 段 6=[13,14]↑ -> [4,7) 交为空 (15 > 14)！
    # 检查所有合法中心在 [20, 21, 20, 21, 15, 16, 13, 14, 10, 11] 上的切点 9 信号！
    prices_t2 = [20, 21, 20, 21, 15, 16, 13, 14, 10, 11]
    xs_t2 = legs(prices_t2)
    z1_2 = center_window(xs_t2, 0, 4)
    z2_2 = center_window(xs_t2, 5, 8)
    print("\nCandidate R2t v2 prices:", prices_t2)
    all_c2 = [center_window(xs_t2, i, j) for i in range(len(xs_t2)) for j in range(i+3, len(xs_t2)+1)]
    all_c2 = [c for c in all_c2 if c is not None]
    print("  All valid centers:", [(c.start, c.stop, c.core) for c in all_c2])
    ft2 = Finished(0, 9, (z1_2, z2_2))
    print("  check_finished(0, 9, [z1, z2]):", check_finished(xs_t2, 0, 9, [z1_2, z2_2]))
    print("  classify_trend:", classify_trend(ft2))
    # 检查任意合法分解 d' (包括有完成块触发 firstPoint，或无完成块触发 third/osc) 在 cut=9 的信号！
    any_sig = False
    for ch in all_center_chains(xs_t2, 0, 9, max_c=2):
        # 查作为完成块 [0, 9) 时有没有 firstPoint
        comp = [Finished(0, 9, tuple(ch))] if (ch and check_finished(xs_t2, 0, 9, ch)) else []
        marks = [0, 9] if comp else [0]
        for o in range(10):
            for cd in (make_honest_closing(xs_t2), tuple("up" for _ in xs_t2), tuple("down" for _ in xs_t2)):
                d_try = make_decomp(xs_t2, marks, comp, ch, origin=o, depth=1, closing_dirs=cd)
                if any_four_signal(d_try, const_true_judge, 9):
                    print("  HIT at cut=9:", [(c.start, c.stop, c.core) for c in ch], "origin=", o, "comp=", bool(comp), "cd=", cd[-1])
                    any_sig = True
                    break
            if any_sig:
                break
        if any_sig:
            break
    if not any_sig:
        print("  CONFIRMED: ZERO signal across ALL tested d' at cut=9 (R2t counterexample)!")

def test_carry9_r2():
    print("\n=== 3. Test carryNineRule.default under R1 & R2 ===")
    # 用上面找到的 9 段封顶反例 [2, 7, 3, 7, 2, 6, 4, 5, 2, 3]
    p = [2, 7, 3, 7, 2, 6, 4, 5, 2, 3]
    xs = legs(p)
    z = center_window(xs, 0, 9)
    print("carry9 9-seg example:", p, "carry_class_default(0,9)=", carry_class_default(xs, 0, 9))
    print("  z=[0,9):", z.core)
    # 检查在 R1 下是否无信号
    d = make_decomp(xs, [0, 9], [Finished(0, 9, (z,))], [z], origin=0)
    r1_ok = any(any_four_signal(d.reorigin(o), const_true_judge, 9) for o in range(10))
    print("  R1 ok at cut=9:", r1_ok)
    # 查 R2：由于 [6,9) = [4,5]↑,[5,2]↓,[2,3]↑ 不能成核（4 > 3），检查有没有任何其他中心在 cut=9 给信号
    all_c = [c for i in range(9) for j in range(i+3, 10) if (c := center_window(xs, i, j)) is not None]
    r2_hit = None
    for ch in all_center_chains(xs, 0, 9, max_c=2):
        for o in range(10):
            d2 = make_decomp(xs, [0], [], ch, origin=o)
            if any_four_signal(d2, const_true_judge, 9):
                r2_hit = ([(c.start, c.stop, c.core) for c in ch], o)
                break
        if r2_hit:
            break
    print("  R2 hit on this 9-seg example:", r2_hit)

def test_item7_wider():
    print("\n=== 4. Wider Item 7 Exhaustive Check (alt len=7, vals 0..3; non-alt len 3..5, vals 0..2) ===")
    t0 = time.time()
    # 严格交替 len=7, vals 0..3
    alt7 = []
    def gen7(cur):
        if len(cur) == 8:
            alt7.append(cur)
            return
        last = cur[-1]
        if len(cur) == 1:
            for nxt in range(4):
                if nxt != last:
                    gen7(cur + [nxt])
        else:
            prev_up = cur[-1] > cur[-2]
            for nxt in range(4):
                if (prev_up and nxt < last) or ((not prev_up) and nxt > last):
                    gen7(cur + [nxt])
    for s0 in range(4):
        gen7([s0])
    print(f"Generated {len(alt7)} strictly alternating polylines of len=7 (vals 0..3).")
    r1_tot, r1_fail = 0, 0
    r2_tot, r2_fail = 0, 0
    r2_ex = []
    for p in alt7:
        xs = legs(p)
        chains = all_center_chains(xs, 0, 7, max_c=2)
        # 检查块 [0, 7)
        r2_ok = None
        for ch in chains:
            if not ch or not check_finished(xs, 0, 7, ch):
                continue
            b = Finished(0, 7, tuple(ch))
            if classify_trend(b) is None:
                continue
            d = make_decomp(xs, [0, 7], [b], ch, origin=0)
            r1_tot += 1
            if not any(any_four_signal(d.reorigin(o), const_true_judge, 7) for o in range(8)):
                r1_fail += 1
            if r2_ok is None:
                r2_ok = False
                for ch2 in chains:
                    for o in range(8):
                        if any_four_signal(make_decomp(xs, [0], [], ch2, origin=o), const_true_judge, 7):
                            r2_ok = True
                            break
                    if r2_ok:
                        break
            r2_tot += 1
            if not r2_ok:
                r2_fail += 1
                if len(r2_ex) < 3:
                    r2_ex.append((p, [(c.start, c.stop, c.core) for c in ch]))
    print(f"Alt len=7 done in {time.time()-t0:.2f}s: r1_tot={r1_tot}, r1_fail={r1_fail}; r2_tot={r2_tot}, r2_fail={r2_fail}")
    if r2_ex:
        print("  len=7 R2 counterexamples:", r2_ex)

def test_strongest_general_segs():
    print("\n=== 5. strongest_thirdPoint_on_extended_view on Wild Legal Segs & Dropping hstart/hstop ===")
    rng = random.Random(9999)
    wild_hits, wild_fails = 0, 0
    drop_hstop_cex = False
    drop_hstart_cex = False
    for _ in range(30000):
        side = rng.choice(["up", "down"])
        # 10 个随机合法段（故意让 range, entry, exit, dir 独立随机，但对满足前提的保留约束）
        # 为了提高命中率，先造一个框架再随机化非约束字段
        if side == "up":
            z1_lo, z1_hi = 30, 35
            z2_lo, z2_hi = 10, 15
            xs = []
            # z1: 0..3
            for i in range(3):
                lo = rng.randint(25, z1_lo)
                hi = rng.randint(z1_hi, 40)
                en = rng.randint(lo, hi)
                ex = rng.randint(lo, hi)
                xs.append(Seg(rng.choice(["up", "down"]), Bar(lo, hi), en, ex))
            # conn: 3
            xs.append(Seg("down", Bar(12, 32), 30, 15))
            # z2: 4..7
            for i in range(3):
                lo = rng.randint(5, z2_lo)
                hi = rng.randint(z2_hi, 20)
                en = rng.randint(lo, hi)
                ex = rng.randint(lo, hi)
                xs.append(Seg(rng.choice(["up", "down"]), Bar(lo, hi), en, ex))
            # c: 7 (exit < z2_lo)
            c_ex = rng.randint(1, z2_lo - 1)
            c_lo = rng.randint(0, c_ex)
            c_hi = rng.randint(z2_lo, 22) # 使其与 z2.core 重叠以便延伸
            xs.append(Seg(rng.choice(["up", "down"]), Bar(c_lo, c_hi), rng.randint(c_lo, c_hi), c_ex))
            # rebound: 8 (entry = c_ex, exit > z2_hi)
            r_ex = rng.randint(z2_hi + 2, 30)
            xs.append(Seg("up", Bar(c_ex, r_ex), c_ex, r_ex))
            # test: 9 (entry = r_ex, range.lo > z2_hi)
            t_lo = rng.randint(z2_hi + 1, r_ex)
            t_hi = rng.randint(r_ex, 35)
            xs.append(Seg("down", Bar(t_lo, t_hi), r_ex, rng.randint(t_lo, t_hi)))
        else:
            z1_lo, z1_hi = 10, 15
            z2_lo, z2_hi = 30, 35
            xs = []
            for i in range(3):
                lo = rng.randint(5, z1_lo)
                hi = rng.randint(z1_hi, 20)
                xs.append(Seg(rng.choice(["up", "down"]), Bar(lo, hi), rng.randint(lo, hi), rng.randint(lo, hi)))
            xs.append(Seg("up", Bar(12, 32), 15, 30))
            for i in range(3):
                lo = rng.randint(25, z2_lo)
                hi = rng.randint(z2_hi, 40)
                xs.append(Seg(rng.choice(["up", "down"]), Bar(lo, hi), rng.randint(lo, hi), rng.randint(lo, hi)))
            c_ex = rng.randint(z2_hi + 1, 45)
            c_lo = rng.randint(22, z2_hi)
            c_hi = rng.randint(c_ex, 50)
            xs.append(Seg(rng.choice(["up", "down"]), Bar(c_lo, c_hi), rng.randint(c_lo, c_hi), c_ex))
            r_ex = rng.randint(10, z2_lo - 2)
            xs.append(Seg("down", Bar(r_ex, c_ex), c_ex, r_ex))
            t_hi = rng.randint(r_ex, z2_lo - 1)
            t_lo = rng.randint(5, r_ex)
            xs.append(Seg("up", Bar(t_lo, t_hi), r_ex, rng.randint(t_lo, t_hi)))

        z1 = center_window(xs, 0, 3)
        z2 = center_window(xs, 4, 7)
        if z1 is None or z2 is None or not check_finished(xs, 0, 8, [z1, z2]):
            continue
        cd = [rng.choice(["up", "down"]) for _ in range(10)]
        cd[7] = flip(side)
        d = make_decomp(xs, [0, 8], [Finished(0, 8, (z1, z2))], [z1, z2], origin=8, depth=1, closing_dirs=cd)
        if second_strength(d, const_true_judge, side, 10) != "strongest":
            continue
        z_ext = center_window(xs, 4, 9)
        if z_ext is None:
            continue
        d2 = make_decomp(xs, [0], [], [z_ext], origin=rng.randint(0, 4), depth=rng.choice([0, 1]), closing_dirs=cd)
        if d2.recent(d2.origin, 10) == z_ext:
            wild_hits += 1
            if not third_point(d2, side, 10):
                wild_fails += 1
        # 检查去掉 hstop（让 z' 停在 8 即 z'.stop = 8，而不是 9）：
        if not drop_hstop_cex:
            z_short = center_window(xs, 4, 8)
            if z_short is not None:
                d_short = make_decomp(xs, [0], [], [z_short], origin=0, depth=1, closing_dirs=cd)
                if d_short.recent(0, 10) == z_short and not third_point(d_short, side, 10):
                    drop_hstop_cex = True
        # 检查去掉 hstart（让 z' 从 5 开始延伸到 9）：
        if not drop_hstart_cex:
            z_shift = center_window(xs, 5, 9)
            if z_shift is not None:
                d_shift = make_decomp(xs, [0], [], [z_shift], origin=0, depth=1, closing_dirs=cd)
                if d_shift.recent(0, 10) == z_shift and not third_point(d_shift, side, 10):
                    drop_hstart_cex = True

    print(f"  Wild legal Segs: hits={wild_hits}, fails={wild_fails}")
    print(f"  Dropping hstop yields counterexample: {drop_hstop_cex}")
    print(f"  Dropping hstart yields counterexample: {drop_hstart_cex}")

if __name__ == "__main__":
    test_r2_with_shape()
    test_r2_trend_only()
    test_carry9_r2()
    test_item7_wider()
    test_strongest_general_segs()
