"""用股票鞅、远月鞅解出同一棵树；按股票历史筛全叶，直接对各期限支付加权。"""
from decimal import Decimal as D, getcontext, ROUND_HALF_UP

getcontext().prec = 360
q = D(1) / 200
S = [D(1000 + 220*(t % 2) + 6*t) for t in range(82)]
def phi(x):
    return x/2 + (x + (1+(-x).exp()).ln())/100
L = [806 - phi(D(806)) + phi(s-900 + 5*(81-t)) for t,s in enumerate(S)]
# (股票的完整历史，叶概率)
leaves = [(tuple(S),q**81)]
for t in range(81):
    hi = (L[t] - q*L[t+1])/5100
    mid = (S[t] - q*S[t+1] - 6000*hi)/900
    zero = 1 - q - mid - hi
    assert min(hi,mid,zero) > 0
    for exit_price,prob in [(0,zero),(900,mid),(6000,hi)]:
        leaves.append((tuple(S[:t+1] + [D(exit_price)]*(81-t)),q**t*prob))
assert len(leaves) == 244 and abs(sum(p for _,p in leaves)-1) < D('1e-355')
def quote_row(t,m):
    atom = [(path,p) for path,p in leaves if path[:t+1] == tuple(S[:t+1])]
    mass = sum(p for _,p in atom)
    assert abs(mass-q**t) < D('1e-354')
    return sum(p*max(path[m]-900,0) for path,p in atom)/mass

def tick(x):
    return int((100*x).to_integral_value(rounding=ROUND_HALF_UP))

P = {m:[quote_row(t,m) for t in range(7)] for m in (7,81)}
print("t 正股(元) m=7(元) m=81(元) m=7(分) m=81(分)")
for t in range(7):
    print(t,S[t],*(format(P[m][t],'.12f') for m in P),*(tick(P[m][t]) for m in P))
for m in P:
    a=P[m]
    print(f"m={m} 前减后(元) = {a[3]-a[2]-a[5]+a[4]:.15E}")
print(f"t=6原子质量 = {q**6}；叶数 = {sum(h[:7]==tuple(S[:7]) for h,p in leaves)}")
assert [tick(x) for x in P[7]] == [65249,76520,65351,76622,65453,76723,65352]
assert [tick(x) for x in P[81]] == [65249,76520,65351,76622,65453,76724,65555]
assert D('.009') < (P[7][3]-P[7][2])-(P[7][5]-P[7][4]) < D('.012')
assert P[81][3]-P[81][2] < P[81][5]-P[81][4]
print("第5拍固定后，按第6拍正股价格分组：S6 | 叶数 | 两约第6拍价格(分) | 近月(越沿,触核)")
t5 = [(h,p) for h,p in leaves if h[:6] == tuple(S[:6])]
for s6 in (0,900,1036,6000):
    group = [(h,p) for h,p in t5 if h[6] == s6]
    assert group
    mass = sum(p for _,p in group)
    ticks = [tick(sum(p*max(h[m]-900,0) for h,p in group)/mass) for m in (7,81)]
    confirma = (ticks[0] <= 76520, 65351 <= ticks[0] <= 76520)
    assert confirma == (s6 != 6000, s6 == 1036)
    print(s6,len(group),*ticks,*confirma)
assert len(t5) == 229
