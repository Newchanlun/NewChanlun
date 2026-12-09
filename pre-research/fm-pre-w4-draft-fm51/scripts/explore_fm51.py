#!/usr/bin/env python3
"""FM-51 小模型实算与穷举核验脚本。"""
from fractions import Fraction
import math

def test_half_peak_area():
    print("=== 1. SymUnimodalBarGroupHyp & halfPeakArea 实算 ===")
    def half_peak(hs):
        k = len(hs) // 2
        s = sum(hs[:k], Fraction(0))
        if len(hs) % 2 == 1:
            s += hs[k] / 2
        return s

    def is_sym(hs):
        return hs == list(reversed(hs))

    def is_unimodal_nonneg(hs):
        if not hs or not is_sym(hs):
            return False
        if any(x < 0 for x in hs):
            return False
        left = hs[: (len(hs) + 1) // 2]
        return all(left[i] <= left[i + 1] for i in range(len(left) - 1))

    # 穷举长度 0..6，元素取 {-1, 0, 1, 2}
    vals = [Fraction(-1), Fraction(0), Fraction(1), Fraction(2)]
    sym_total = 0
    sym_eq_ok = 0
    sym_only_no_unimodal_ok = 0
    nonsym_neq_witness = None
    unimodal_total = 0
    unimodal_scale_ok = 0

    from itertools import product
    for L in range(0, 7):
        for tup in product(vals, repeat=L):
            hs = list(tup)
            eq = (sum(hs, Fraction(0)) == 2 * half_peak(hs))
            if is_sym(hs):
                sym_total += 1
                if eq:
                    sym_eq_ok += 1
                if not is_unimodal_nonneg(hs) and eq:
                    sym_only_no_unimodal_ok += 1
            else:
                if not eq and nonsym_neq_witness is None:
                    nonsym_neq_witness = hs
            if is_unimodal_nonneg(hs):
                unimodal_total += 1
                # 正缩放测试 a = 3/2
                hs_s = [Fraction(3, 2) * x for x in hs]
                if is_unimodal_nonneg(hs_s) and half_peak(hs_s) == Fraction(3, 2) * half_peak(hs):
                    unimodal_scale_ok += 1

    print(f"对称列表总数={sym_total}, sum==2*halfPeakArea 成立={sym_eq_ok}")
    print(f"对称但非单峰/非负仍满足等式={sym_only_no_unimodal_ok}")
    print(f"非对称使等式失效的最短例={nonsym_neq_witness}")
    print(f"SymUnimodalBarGroupHyp 成立数={unimodal_total}, 正缩放保持数={unimodal_scale_ok}")

def test_quadratic_window():
    print("\n=== 2. 显式二次截止时刻与闭式上界实算 ===")
    def quad_val(dist0, vel0, B, gamma, m):
        return dist0 + m * (vel0 + B) - gamma * Fraction(m * (m + 1), 2)

    # 尝试闭式 M 候选：
    # 当 m >= 1，要 dist0 + m*(vel0+B) <= gamma*m*(m+1)/2
    # 注意若 m >= ceil(max(0, 2*(vel0+B)/gamma)) + ceil(max(0, 2*dist0/gamma)) + 1 ?
    # 设 K1 = max(0, ceil(2*(vel0+B)/gamma)), K2 = max(0, ceil(2*dist0/gamma))
    # 若 m >= K1 + K2 + 1? 验证 m >= 2*(max(0, vel0+B) + max(0, dist0))/gamma
    # 精确分解: gamma*m*(m+1)/2 = (gamma*m/2)*m + (gamma*m/2)
    # 只要 gamma*m/2 >= max(0, vel0+B) 且 gamma*m/2 >= max(0, dist0)（若 m>=1，则 (gamma*m/2)*m >= m*max(0,vel0+B) 且 gamma*m/2 >= max(0,dist0)）！
    # 验证一下：若 m >= 1 且 gamma*m/2 >= max(0, vel0+B) + max(0, dist0)？
    # 不需要相加！只要设 A = max(0, vel0+B), D = max(0, dist0),
    # 对任意 m >= 1:
    #   gamma*m*(m+1)/2 = (gamma*m/2) * m + (gamma*m/2) * 1
    #   若 gamma*m/2 >= A 且 gamma*m/2 >= D，
    #   则 (gamma*m/2)*m >= A*m >= m*(vel0+B) 且 (gamma*m/2) >= D >= dist0！
    #   相加即得 gamma*m*(m+1)/2 >= dist0 + m*(vel0+B)！
    # 所以令 m >= max(1, ceil(2 * max(A, D) / gamma)) 就一定成立！而且若 dist0 <= 0，取 m = 0 即成立！
    def closed_bound(dist0, vel0, B, gamma):
        if dist0 <= 0:
            return 0
        A = max(Fraction(0), vel0 + B)
        D = max(Fraction(0), dist0)
        q = 2 * max(A, D) / gamma
        m = math.ceil(q)
        return max(1, m)

    ok = 0
    total = 0
    for dist0 in [Fraction(-3), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(5), Fraction(20)]:
        for vel0 in [Fraction(-5), Fraction(0), Fraction(1), Fraction(4)]:
            for B in [Fraction(0), Fraction(1, 3), Fraction(3), Fraction(10)]:
                for gamma in [Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(3)]:
                    total += 1
                    M = closed_bound(dist0, vel0, B, gamma)
                    val = quad_val(dist0, vel0, B, gamma, M)
                    assert val <= 0, f"FAIL: {dist0},{vel0},{B},{gamma} -> M={M}, val={val}"
                    ok += 1
    print(f"闭式上界测试总数={total}, 全部满足二次不等式={ok}")

    # 验证紧度：存在极值轨迹使前 M-1 步均在核外，恰好第 a+M 步触及核沿！
    # 例：hi = 0, x(0) = 0, x(1) = 1 (v0 = 1, dist0 = 1), B = 0, gamma = 1, restore = -1, r = 0
    # 轨迹: x(0)=0, x(1)=1, v(1)=v0-1=0 -> x(2)=1, v(2)=-1 -> x(3)=0 <= 0!
    # 二次式: 1 + m*1 - 1*m*(m+1)/2:
    #   m=0: 1 > 0
    #   m=1: 1 + 1 - 1 = 1 > 0
    #   m=2: 1 + 2 - 3 = 0 <= 0! 恰好在 t = 1 + 2 = 3 触沿，t = 1, 2 均 > 0!
    xs = [Fraction(0), Fraction(1)]
    for t in range(5):
        # x(t+2) = 2*x(t+1) - x(t) - 1
        xs.append(2 * xs[-1] - xs[-2] - 1)
    print(f"紧度见证轨道 (hi=0, onset=0, B=0, gamma=1): x[0..4]={xs[:5]}")
    for m in range(4):
        print(f"  m={m}: quad={quad_val(Fraction(1), Fraction(1), Fraction(0), Fraction(1), m)}, x(1+m)={xs[1+m]}")

def test_linear_pullback_counterexample():
    print("\n=== 3. 线性回复替代一致回复的反例实算 (x(t)=2^-t) ===")
    # anchor = [-1, 0], restore(p) = -p, x(t) = 2^(-t)
    x = lambda t: Fraction(1, 2) ** t
    r = lambda t: (x(t + 2) - x(t + 1)) - (x(t + 1) - x(t)) - (-x(t + 1))
    s = Fraction(0)
    for t in range(10):
        rt = r(t)
        assert rt == Fraction(3, 4) * (Fraction(1, 2) ** t)
        s += max(Fraction(0), rt)
    print(f"前 10 项残余推力和={s} <= 3/2={Fraction(3,2)}, x(9)={x(9)} > 0")

def test_step_bound_and_hit_core():
    print("\n=== 4. 步长不超过核宽时的落核 vs 跳穿反例实算 ===")
    # 跳穿：anchor=[3,5], x(8)=8, x(9)=1 -> 步长 7 > 核宽 2，跳穿
    # 落核：anchor=[3,5], 核宽 2, 若每步 |x(t+1)-x(t)| <= 2 且 x(0)=6 > 5，
    # 首次 x(t) <= 5 时 x(t-1) > 5 故 x(t) >= x(t-1) - 2 > 3，必落 [3, 5]！
    print("核宽=2, x(t-1)>5 且 |x(t)-x(t-1)|<=2 => x(t)>3, 故 x(t)∈(3,5]⊂[3,5]")

def test_affine_equiv():
    print("\n=== 5. 正仿射等变小模型实算 ===")
    # 测 InertiaHyp, ExhaustionHyp, PullbackHyp, LinearPullbackHyp 在 a > 0 与 a <= 0 的表现
    for a in [Fraction(1, 2), Fraction(3), Fraction(-1), Fraction(0)]:
        b = Fraction(7, 3)
        # 原路径 x = [1, 3, 2, 5], cap = 4
        x = [Fraction(1), Fraction(3), Fraction(2), Fraction(5)]
        d2 = [abs((x[t+2]-x[t+1])-(x[t+1]-x[t])) for t in range(2)]
        xp = [a*v + b for v in x]
        d2p = [abs((xp[t+2]-xp[t+1])-(xp[t+1]-xp[t])) for t in range(2)]
        print(f"  a={a}, b={b}: d2={d2}, d2'={d2p}, a*d2={[a*v for v in d2]}")

if __name__ == "__main__":
    test_half_peak_area()
    test_quadratic_window()
    test_linear_pullback_counterexample()
    test_step_bound_and_hit_core()
    test_affine_equiv()
