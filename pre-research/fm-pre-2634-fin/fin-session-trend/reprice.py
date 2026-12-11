"""独立计算：由实际股票路径相同的前缀分组，不使用 Lean 的节点编号或尾组公式。"""
from fractions import Fraction as F

STOCK = (152,162,161,153,154,160,150,130,118,126,125,117,119,123,F("122.006"),F("102.002"),121,122)
def roll(d):
    live = STOCK + (122+d,)
    path = [live[:j+1] + (2*live[j]-live[j+1],)*(18-j) if j<18 else live for j in range(19)]
    weights = [F(1,2**min(j+1,18)) for j in range(19)]
    assert sum(weights)==1 and all(x>=0 for h in path for x in h)
    def law(asset,t,w):
        atm = [v for v in range(19) if path[v][:t+1]==path[w][:t+1]]
        return sum(weights[v]*asset[v] for v in atm)/sum(weights[v] for v in atm)
    def call(m,t,w): return law([max(h[m]-2,0) for h in path],t,w)
    def tick(x): return (100*x+F(1,2))//1
    for t in range(18):
        for w,h in enumerate(path):
            assert law([v[t+1] for v in path],t,w) == h[t]
            for m in (17,18):
                assert call(m,t,w)==law([call(m,t+1,v) for v in range(19)],t,w)
    print(f'D={d}; 19 positive leaves, martingale on every node')
    for m in (17,18):
        series=[call(m,i,18) for i in range(17)]
        ticks=[tick(x) for x in series]
        print(f'T={m} spine (cents)',ticks)
        print(' b,c exact (yuan):',series[6]-series[7],series[14]-series[15],
              ' ; cents:',ticks[6]-ticks[7],ticks[14]-ticks[15])
        print(' t=16 conditional successors (stock, call cents):',
              sorted({(path[v][16],tick(call(m,16,v))) for v in range(15,19)}))
    return
if __name__=='__main__':
    for width in (120,F("120.12")): roll(width)
