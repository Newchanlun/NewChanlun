#!/usr/bin/env python3
"""FM-51 第 3 项：惯性下的三条界，精确有理数实算。

口径：主干 Chan.Proxy.macdSeq (MacdParams.firstValue 12 26 9)，逐行照 Lean 定义重写：
  alpha = 2/(N+1)，首值播种 fast0 = slow0 = price 0，dea0 = fast0 - slow0 = 0，
  第 k+1 步 fast/slow 用 price (k+1) 更新，dea 用当步 fast - slow 更新，hist = 2*(dif - dea)。
惯性：InertiaHyp x a := 0 <= a ∧ ∀ t, |x(t+2) - 2x(t+1) + x t| <= a。
「见顶那根」：下标 t 满足 price (t+1) <= price t。

输出：
  (1) 核系数 k_j = (25/27)^(j+1) - (11/13)^(j+1) 与 macdSeq 的一致性；
  (2) S_dif(t) = sum_{j<t} (j+1) k_j 与 S_dea(t) 的精确值、单调性、与 133、161 的差；
  (3) 两个级数的闭式极限（精确有理数）；
  (4) 极值路径（二阶差分恒为 -a、见顶下一步速度为 0）上 macdSeq 恰好取到 a*S(t)；
  (5) 有界穷举：二阶差分取 {-1,0,1}（a=1）、初速取若干值，检查每个见顶下标处 DIF <= 133、DEA <= 161，
      并检查「DEA 峰值超过 161 则见顶前必有绿柱」与它的 DIF 变体；
  (6) 去惯性反例（手给价格）上的读数。
"""
from fractions import Fraction as F
import itertools, sys

Q12, Q26, Q9 = F(11, 13), F(25, 27), F(4, 5)


def macd_seq(price, T):
    """照 Chan.Proxy.macdSeq 首值播种 12/26/9 逐步计算，返回 [(dif, dea, hist)] for t=0..T。"""
    af, as_, ad = F(2, 13), F(2, 27), F(2, 10)
    fast = price(0); slow = price(0); dea = fast - slow
    out = [(fast - slow, dea, 2 * ((fast - slow) - dea))]
    for k in range(T):
        p = price(k + 1)
        fast = (1 - af) * fast + af * p
        slow = (1 - as_) * slow + as_ * p
        dea = (1 - ad) * dea + ad * (fast - slow)
        dif = fast - slow
        out.append((dif, dea, 2 * (dif - dea)))
    return out


def k(j):
    return Q26 ** (j + 1) - Q12 ** (j + 1)


from functools import lru_cache


@lru_cache(maxsize=None)
def s_dif(t):
    return sum((j + 1) * k(j) for j in range(t))


@lru_cache(maxsize=None)
def s_dea(t):
    # DEA_t = sum_{i<t} (1-q9) q9^i DIF_{t-i}；DIF_{t-i} <= a * sum_{j<t-i} (i+j+1) k_j
    return sum((1 - Q9) * Q9 ** i * sum((i + j + 1) * k(j) for j in range(t - i)) for i in range(t))


def main():
    log = []
    w = log.append
    # (3) 闭式极限
    lim_dif = Q26 / (1 - Q26) ** 2 - Q12 / (1 - Q12) ** 2
    mass = Q26 / (1 - Q26) - Q12 / (1 - Q12)
    lim_dea = lim_dif + (Q9 / (1 - Q9)) * mass
    w(f"闭式: sum_(j>=0) (j+1) k_j = {lim_dif}；sum_(j>=0) k_j = {mass}；DEA 极限 = {lim_dif} + (q9/(1-q9))*{mass} = {lim_dea}")
    w(f"另：见顶定义改为 price t <= price (t-1)（下标后移一根）时 DIF 上确界 = {lim_dif - mass}")
    assert lim_dif == 133 and lim_dea == 161
    # (1) 核表示：随机路径上 dif_t == sum k_j dP_{t-j}
    import random
    random.seed(51)
    for trial in range(200):
        T = random.randint(0, 25)
        xs = [F(random.randint(-20, 20), random.randint(1, 5)) for _ in range(T + 1)]
        seq = macd_seq(lambda i: xs[i], T)
        for t in range(T + 1):
            ker = sum(k(j) * (xs[t - j] - xs[t - j - 1]) for j in range(t))
            assert seq[t][0] == ker, (trial, t)
    w("核表示 DIF_t = sum_{j<t} k_j (P_{t-j} - P_{t-j-1}) 与 macdSeq 在 200 条随机路径（长 <= 26）上逐点精确相等")
    # (2) 部分和
    prev_d = prev_e = F(-1)
    rows = []
    for t in list(range(0, 41)) + [60, 100, 200, 400]:
        d, e = s_dif(t), s_dea(t)
        rows.append((t, d, e))
    for t in range(0, 401):
        d = s_dif(t)
        assert d > prev_d or t == 0
        assert d < 133
        prev_d = d
    for t in range(0, 161):
        e = s_dea(t)
        assert e > prev_e or t == 0
        assert e < 161
        prev_e = e
    w("S_dif(t) 在 t=0..400 严格递增且 < 133；S_dea(t) 在 t=0..160 严格递增且 < 161")
    for t, d, e in rows:
        w(f"  t={t:4d}  S_dif={float(d):.6f}  133-S_dif={float(133 - d):.3e}  S_dea={float(e):.6f}  161-S_dea={float(161 - e):.3e}")
    # (4) 极值路径：dP_s = (t+1-s) a，a = 1
    for t in range(0, 40):
        a = F(1)
        def price(i, t=t):
            # P_0 = 0，P_s = sum_{r=1..s} (t+1-r)，s>t 后速度继续减
            return sum(F(t + 1 - r) for r in range(1, i + 1))
        seq = macd_seq(price, t + 1)
        assert price(t + 1) <= price(t)
        assert seq[t][0] == s_dif(t), t
        assert seq[t][1] == s_dea(t), t
        for i in range(t + 1):  # 惯性
            assert abs(price(i + 2) - 2 * price(i + 1) + price(i)) <= a
    w("极值路径（P_s 速度 t+1-s，二阶差分恒 -1）在 t=0..39 上 macdSeq 的 DIF、DEA 恰等于 S_dif(t)、S_dea(t)：逐 t 的上确界可达，跨 t 的上确界 133、161 不可达")
    # (5) 有界穷举
    cnt_paths = cnt_tops = 0
    viol = []
    dif_variant_fail = None
    green_checked = 0
    T = 10
    for v1 in [F(-3), F(0), F(1), F(5), F(12)]:
        for dd in itertools.product([-1, 0, 1], repeat=T - 1):
            xs = [F(0), v1]
            v = v1
            for d in dd:
                v += d
                xs.append(xs[-1] + v)
            cnt_paths += 1
            seq = macd_seq(lambda i: xs[i], T)
            for t in range(T):  # 需要 price (t+1)
                if xs[t + 1] <= xs[t]:
                    cnt_tops += 1
                    dif, dea, _ = seq[t]
                    if dif > s_dif(t) or dea > s_dea(t):
                        viol.append((v1, dd, t))
                    # 绿柱：存在 s<=t, DEA_s > 161 -> 存在 u in (s,t] hist<0（a=1 时 161 太大，改用逐 t 界 S_dea(t) 检查同型命题）
                    for s in range(t + 1):
                        if seq[s][1] > s_dea(t):
                            green_checked += 1
                            assert any(seq[u][2] < 0 for u in range(s + 1, t + 1)), (v1, dd, s, t)
                        if dif_variant_fail is None and seq[s][0] > s_dif(t) and not any(seq[u][2] < 0 for u in range(s + 1, t + 1)):
                            dif_variant_fail = (v1, dd, s, t, seq[s][0], s_dif(t))
    w(f"有界穷举：a=1，初速 v1∈{{-3,0,1,5,12}}，二阶差分∈{{-1,0,1}}^9，共 {cnt_paths} 条路径、{cnt_tops} 个见顶下标；DIF<=S_dif(t)、DEA<=S_dea(t) 违例 {len(viol)} 个")
    w(f"  「DEA_s 超过见顶下标的逐 t 界则 (s,t] 内必有绿柱」实例 {green_checked} 个，全部成立")
    w(f"  DIF 变体（DIF_s 超界则 (s,t] 内必有绿柱）首个反例：{dif_variant_fail}")
    assert not viol
    # (5b) 长视界随机族：a=1，速度先升后降（加 {-1,0,1} 噪声），视界 <= 140，检查 133、161 与绿柱命题
    random.seed(2730)
    n_paths = n_tops = n_green = 0
    dif_cex = None
    for trial in range(1500):
        A = random.randint(0, 45); C = random.randint(0, 30); v0 = random.randint(-5, 40)
        dd = [1] * A + [0] * C
        dd += [random.choice([-1, -1, -1, 0, 1]) for _ in range(140 - len(dd))]
        dd = dd[:139]
        xs = [F(0), F(v0)]; v = F(v0)
        for d in dd:
            v += d; xs.append(xs[-1] + v)
        T = len(xs) - 1
        seq = macd_seq(lambda i: xs[i], T)
        n_paths += 1
        maxdea_before = []
        for t in range(T):
            if xs[t + 1] <= xs[t]:
                n_tops += 1
                assert seq[t][0] <= 133 and seq[t][1] <= 161, (trial, t)
                for s in range(t + 1):
                    if seq[s][1] > 161:
                        n_green += 1
                        assert any(seq[u][2] < 0 for u in range(s + 1, t + 1)), (trial, s, t)
                    if dif_cex is None and seq[s][0] > 133 and not any(seq[u][2] < 0 for u in range(s + 1, t + 1)):
                        dif_cex = (trial, s, t, float(seq[s][0]), float(seq[t][0]), float(seq[t][1]))
    w(f"长视界随机族（种子 2730）：a=1，{n_paths} 条路径（长 <= 141，先加速 A<=45 根、匀速 C<=30 根，再随机 {{-1,0,1}} 偏减速），见顶下标 {n_tops} 个，DIF<=133、DEA<=161 全部成立；「DEA_s>161 则 (s,t] 内有绿柱」实例 {n_green} 个全部成立")
    w(f"  DIF 读法变体（DIF_s>133 则 (s,t] 内有绿柱）首个反例 (trial, s, t, DIF_s, DIF_t, DEA_t)：{dif_cex}")
    # (6) 去惯性反例：手给价格（情形 F 形状：上冲后断崖下跌），a = 1
    caseF = [F(0), F(2000), F(4001), F(6003), F(6003 - 8), F(6003 - 16), F(6003 - 24), F(6003 - 32), F(6003 - 40)]
    def pF(i):
        return caseF[i] if i < len(caseF) else caseF[-1]
    seqF = macd_seq(pF, 10)
    t = 3
    w("去惯性反例 caseF（手给）：价格 0,2000,4001,6003 后 5 根各跌 8 共跌 40，再走平；a = 1")
    for i in range(0, 6):
        w(f"  t={i} P={pF(i)} d2={pF(i+2)-2*pF(i+1)+pF(i)} DIF={seqF[i][0]} (~{float(seqF[i][0]):.4f}) DEA={seqF[i][1]} (~{float(seqF[i][1]):.4f}) hist~{float(seqF[i][2]):.4f}")
    assert pF(t + 1) <= pF(t)
    assert seqF[t][0] > 133 and seqF[t][1] > 161
    assert all(seqF[u][2] >= 0 for u in range(0, t + 1))
    assert all(abs(pF(i + 2) - 2 * pF(i + 1) + pF(i)) <= 1 for i in range(0, t - 1))
    assert abs(pF(t + 1) - 2 * pF(t) + pF(t - 1)) > 1
    w(f"  见顶下标 t=3：P(4)={pF(4)} <= P(3)={pF(3)}；DIF_3 = {seqF[3][0]} > 133；DEA_3 = {seqF[3][1]} > 161；t<=3 无绿柱；见顶前二阶差分均 <= 1，只有见顶那一步 |d2| = {abs(pF(4)-2*pF(3)+pF(2))} > 1")
    print("\n".join(log))


if __name__ == "__main__":
    main()
