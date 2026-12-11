"""用原股历史分组逐叶定价，不读取 Lean 的节点编号、价格表或判定结果。"""
from fractions import Fraction as F

spine = tuple(map(F, ("152", "162", "161", "153", "154", "160", "150", "130",
                      "118", "126", "125", "117", "119", "123", "122.006",
                      "102.002", "121", "122", "242.12")))
paths = [spine[:i+1] + (2*spine[i]-spine[i+1],)*(18-i) for i in range(18)] + [spine]
mass = [F(1, 2**min(i+1, 18)) for i in range(19)]
assert sum(mass) == 1 and min(min(p) for p in paths) >= 0

def mean(values, t, history):
    group = [i for i, path in enumerate(paths) if path[:t+1] == history[:t+1]]
    return sum(mass[i]*values[i] for i in group)/sum(mass[i] for i in group)

def call(m, t, path):
    return mean([max(p[m]-2, 0) for p in paths], t, path)

for t in range(18):
    for path in paths:
        assert mean([p[t+1] for p in paths], t, path) == path[t]
        for expiry in (17, 18):
            assert mean([call(expiry, t+1, p) for p in paths], t, path) == call(expiry, t, path)

def cents(p):
    return (100*p+F(1, 2))//1

print("t,stock_yuan,near_fair_yuan,far_fair_yuan,near_cents,far_cents")
for t, spot in enumerate(spine):
    near, far = (call(expiry, t, spine) for expiry in (17, 18))
    print(t, spot, near, far, cents(near), cents(far), sep=",")
