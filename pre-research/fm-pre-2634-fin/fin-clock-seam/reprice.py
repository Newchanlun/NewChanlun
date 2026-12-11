"""把244个叶按已见股票历史分组，从每张合约自己的到期支付重算，不用 exactGap。"""
from decimal import Decimal as D, localcontext, ROUND_HALF_UP
import csv
import sys


def run():
    with localcontext() as ctx:
        ctx.prec = 70
        stay = D(1)/200
        states = (0, 900, 6000)
        stock = [D(1000+220*(t%2)+6*t) for t in range(82)]

        def phi(x):
            return x/2+(x+(1+(-x).exp()).ln())/100

        long = [806-phi(D(806))+phi(s-900+5*(81-t)) for t,s in enumerate(stock)]
        bary = [(1-(s-c)/900, (s-6000*c/5100)/900, c/5100) for s,c in zip(stock,long)]
        leaves = [(81,None,stay**81)]
        for t in range(81):
            for z in range(3):
                p = bary[t][z]-stay*bary[t+1][z]
                if p <= 0:
                    raise AssertionError((t,z,p))
                leaves.append((t,z,stay**t*p))
        if abs(sum(w for _,_,w in leaves)-1) > D('1e-65'):
            raise AssertionError('叶概率之和')

        def px(i,t,z):
            return stock[i] if i <= t else D(states[z])

        def mean(m,t):
            # 用实际已观测股票前缀逐叶筛选；不从期限差公式反推出报价。
            admitted = [(v,z,w) for v,z,w in leaves if all(px(i,v,z)==stock[i] for i in range(t+1))]
            mass = sum(w for _,_,w in admitted)
            return sum(w*max(px(m,v,z)-900,0) for v,z,w in admitted)/mass

        def tick(x):
            return int((100*x).to_integral_value(rounding=ROUND_HALF_UP))

        prices = {m: [mean(m,t) for t in range(min(m,5)+1)] for m in (81,5,3)}
        check = {81:[65249,76520,65351,76622,65453,76724],
                 5:[65249,76520,65351,76621,65244,35000], 3:[65249,76519,65137,33800]}
        for m,vs in prices.items():
            if list(map(tick,vs)) != check[m]:
                raise AssertionError((m,vs,check[m]))
        table = csv.writer(sys.stdout,delimiter='\t',lineterminator='\n')
        table.writerow(['拍','正股','远月_元','近月5_元','近月3_元','拼接_分'])
        for t,s in enumerate(stock[:6]):
            q = [format(prices[m][t],'.9f') if t<=m else '到期后' for m in (81,5,3)]
            table.writerow([t,s,*q,tick(prices[3 if t<=3 else 81][t])])
        a=prices[5]
        print('近月5原始力度差_前减后',format((a[1]-a[0])-(a[3]-a[2]),'.12f'),sep='\t')
        print('前缀0..4的概率',format(stay**4,'.12f'),sep='\t')


if __name__ == '__main__':
    run()
