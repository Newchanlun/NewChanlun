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

# 每一格按同一组真实正股历史的叶对自己的到期支付重估。
rows = [(t,m,tick(quote_row(t,m))) for m in range(1,82) for t in range(m)]
evens = [r for r in rows if r[0]%2==0]
odds = [r for r in rows if r[0]%2==1]
top = max(evens,key=lambda r:r[2])
bottom = min(odds,key=lambda r:r[2])
assert top[2]<=69329 and 76117<=bottom[2]
print("全部期前存活节点：(时间，到期日，整分报价)；组合", len(rows))
print("偶数拍最大",top,"奇数拍最小",bottom)
for m in (19,81):
    print(f"m={m}、t=0..18（分）", [tick(quote_row(t,m)) for t in range(19)])
print("三类吸收价及期权支付：",[(s,max(s-900,0)) for s in [0,900,6000]])
